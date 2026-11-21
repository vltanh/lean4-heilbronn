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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpmpm

/-! The scalar contradiction of the CR/SH route Rppmmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmpmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((34835740703/627500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((602682169/25100000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3153139651727/138050000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((86891497/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((47475320993/2761000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1813630886983/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((11057/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6512894993/1004000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-83425203131/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht9 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb18 := (Bracket.fact (3,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb19 := (Bracket.fact (8,1,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411273663349/627500000000))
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (154588263/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((154588263/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26799/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 71, 64], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [13, 67, 22], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [12, 60, 39], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [12, 61, 54], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [81, 68, 80, 75, 18], ⟨37, true, (180477/1000000)⟩⟩, ⟨.polynomial 5, [76, 68, 74, 69, 19], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [85, 65, 84, 68, 26], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [66, 58, 65, 59, 16], ⟨126, true, (230777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (230777/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180477/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩, ⟨69, false, (138099/200000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 57, 65, 59, 17], ⟨268, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [2, 56, 70, 57, 13], ⟨234, true, (56763/500000)⟩⟩, ⟨.polynomial 10, [0, 45, 69, 57, 16], ⟨248, true, (109773/1000000)⟩⟩, ⟨.polynomial 11, [0, 49, 67, 50, 22], ⟨489, true, (114051/1000000)⟩⟩, ⟨.polynomial 12, [70, 46, 68, 49, 22], ⟨469, true, (230777/1000000)⟩⟩, ⟨.polynomial 13, [83, 51, 82, 52, 28], ⟨589, true, (111671/1000000)⟩⟩, ⟨.polynomial 14, [87, 65, 79, 72, 10], ⟨26, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [73, 47, 70, 52, 12], ⟨456, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (114051/1000000)⟩, ⟨248, true, (109773/1000000)⟩, ⟨234, true, (56763/500000)⟩, ⟨268, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 4, 65, 63, 18], ⟨248, true, (57329/500000)⟩⟩, ⟨.polynomial 17, [85, 3, 80, 47, 17], ⟨59, true, (10859/100000)⟩⟩, ⟨.polynomial 18, [61, 0, 59, 89, 60, 88, 36], ⟨789, true, (27561/200000)⟩⟩, ⟨.polynomial 19, [77, 87, 6, 97, 70, 93, 28], ⟨16, true, (123163/1000000)⟩⟩, ⟨.polynomial 20, [84, 80, 1, 99, 14, 81, 32], ⟨237, true, (22877/200000)⟩⟩, ⟨.polynomial 21, [48, 11, 65, 80, 67, 79, 30], ⟨136, true, (8711/62500)⟩⟩, ⟨.polynomial 22, [50, 78, 46, 80, 49, 5, 32], ⟨689, true, (17467/125000)⟩⟩, ⟨.polynomial 23, [82, 67, 60, 83, 81, 69, 20], ⟨349, true, (16683/50000)⟩⟩]
def state2 : List Endpoint := [⟨349, true, (16683/50000)⟩, ⟨689, true, (17467/125000)⟩, ⟨136, true, (8711/62500)⟩, ⟨237, true, (22877/200000)⟩, ⟨16, true, (123163/1000000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨248, true, (57329/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 66, 53, 0, 60, 68, 27], ⟨467, true, (9511/100000)⟩⟩, ⟨.polynomial 25, [61, 66, 51, 1, 60, 67, 28], ⟨478, true, (6009/50000)⟩⟩, ⟨.polynomial 26, [63, 79, 18, 64, 84, 56, 36], ⟨569, true, (123163/1000000)⟩⟩, ⟨.polynomial 27, [85, 52, 78, 63, 83, 56, 23], ⟨127, true, (196509/1000000)⟩⟩, ⟨.polynomial 28, [98, 50, 14, 95, 10, 51, 40], ⟨567, true, (97007/1000000)⟩⟩, ⟨.polynomial 29, [19, 58, 88, 74, 22, 4, 35], ⟨267, true, (12149/125000)⟩⟩, ⟨.polynomial 30, [13, 52, 18, 0, 86, 53, 37], ⟨467, true, (98449/1000000)⟩⟩, ⟨.polynomial 31, [102, 8, 95, 4, 101, 53, 29], ⟨578, true, (162057/1000000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (162057/1000000)⟩, ⟨467, true, (98449/1000000)⟩, ⟨267, true, (12149/125000)⟩, ⟨567, true, (97007/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨569, true, (123163/1000000)⟩, ⟨478, true, (6009/50000)⟩, ⟨467, true, (9511/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [50, 27, 103], ⟨357, false, (301509/500000)⟩⟩, ⟨.polynomial 33, [104, 47, 1], ⟨78, false, (310719/500000)⟩⟩, ⟨.polynomial 34, [14, 100, 62], ⟨18, true, (309163/1000000)⟩⟩, ⟨.polynomial 35, [101, 47, 12], ⟨69, false, (643759/1000000)⟩⟩, ⟨.polynomial 36, [15, 86, 78], ⟨239, true, (60077/200000)⟩⟩, ⟨.polynomial 37, [95, 92, 21], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [48, 96, 30], ⟨146, false, (276359/500000)⟩⟩, ⟨.polynomial 39, [49, 11, 75], ⟨247, false, (293493/500000)⟩⟩]
def state4 : List Endpoint := [⟨247, false, (293493/500000)⟩, ⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (60077/200000)⟩, ⟨69, false, (643759/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨78, false, (310719/500000)⟩, ⟨357, false, (301509/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [98, 10, 9], ⟨247, true, (288641/1000000)⟩⟩, ⟨.polynomial 41, [99, 50, 28], ⟨269, false, (276359/500000)⟩⟩, ⟨.polynomial 42, [12, 33, 65], ⟨278, true, (293431/1000000)⟩⟩, ⟨.polynomial 43, [13, 93, 65], ⟨269, true, (35399/125000)⟩⟩, ⟨.polynomial 44, [0, 51, 21], ⟨268, false, (453567/1000000)⟩⟩, ⟨.polynomial 45, [81, 14, 74], ⟨146, true, (284449/1000000)⟩⟩, ⟨.polynomial 46, [82, 20, 72], ⟨148, true, (15309/50000)⟩⟩, ⟨.polynomial 47, [78, 15, 73], ⟨158, true, (348057/1000000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (348057/1000000)⟩, ⟨148, true, (15309/50000)⟩, ⟨146, true, (284449/1000000)⟩, ⟨268, false, (453567/1000000)⟩, ⟨269, true, (35399/125000)⟩, ⟨278, true, (293431/1000000)⟩, ⟨269, false, (276359/500000)⟩, ⟨247, true, (288641/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨158, true, (348057/1000000)⟩, ⟨148, true, (15309/50000)⟩, ⟨146, true, (284449/1000000)⟩, ⟨268, false, (453567/1000000)⟩, ⟨269, true, (35399/125000)⟩, ⟨278, true, (293431/1000000)⟩, ⟨269, false, (276359/500000)⟩, ⟨247, true, (288641/1000000)⟩, ⟨247, false, (293493/500000)⟩, ⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (60077/200000)⟩, ⟨69, false, (643759/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨78, false, (310719/500000)⟩, ⟨357, false, (301509/500000)⟩, ⟨467, true, (98449/1000000)⟩, ⟨267, true, (12149/125000)⟩, ⟨567, true, (97007/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨689, true, (17467/125000)⟩, ⟨136, true, (8711/62500)⟩, ⟨16, true, (123163/1000000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨248, true, (57329/500000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨489, true, (114051/1000000)⟩, ⟨234, true, (56763/500000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180477/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 25, 26, 28, 29, 30, 31, 33, 34, 36, 38, 40, 42, 43, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 74, 75, 76, 77, 78, 79, 81, 84, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 101, 102, 103, 104, 106, 107, 109, 111, 112, 114, 115, 116, 118, 119, 120, 121, 123, 125, 126, 127] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [68, 14], ⟨38, true, (27379/250000)⟩⟩, ⟨.polynomial 49, [58, 7], ⟨129, true, (64129/500000)⟩⟩, ⟨.polynomial 50, [70, 17], ⟨358, true, (5727/50000)⟩⟩, ⟨.polynomial 51, [60, 12], ⟨149, true, (64129/500000)⟩⟩, ⟨.polynomial 52, [76], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 84, 95, 31, 57, 53], ⟨56, false, (118369/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 73, 37, 38, 93, 3, 33], ⟨578, true, (176547/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 25, 92, 95, 93, 67, 64], ⟨179, true, (122227/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (122227/1000000)⟩, ⟨578, true, (176547/1000000)⟩, ⟨56, false, (118369/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨358, true, (5727/50000)⟩, ⟨129, true, (64129/500000)⟩, ⟨38, true, (27379/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [55, 1, 91, 96, 100, 7], ⟨37, true, (182229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [56, 2, 92, 97, 56], ⟨78, false, (151737/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [57, 3, 93, 98, 34, 92], ⟨79, true, (54101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [58, 4, 94, 99, 62, 8], ⟨357, false, (492341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [59, 5, 95, 100, 62, 50], ⟨378, false, (86487/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [59, 71, 97, 35, 104, 79, 78], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [60, 72, 98, 36, 101, 14], ⟨568, true, (64351/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [27, 69, 4, 100, 106, 1, 79], ⟨457, true, (31091/250000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (31091/250000)⟩, ⟨568, true, (64351/500000)⟩, ⟨456, true, (5987/50000)⟩, ⟨378, false, (86487/200000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨79, true, (54101/500000)⟩, ⟨78, false, (151737/250000)⟩, ⟨37, true, (182229/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [28, 70, 5, 101, 103, 1, 43], ⟨578, true, (198659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 72, 101, 102, 108, 1, 82], ⟨456, true, (25261/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [8, 73, 102, 103, 105, 1], ⟨568, true, (68389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 42, 8, 102, 113, 100, 30], ⟨237, true, (159013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [64, 2, 97, 99, 72, 68], ⟨56, false, (293593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [64, 23, 51, 100, 64], ⟨126, false, (249523/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [65, 24, 52, 101, 64, 20], ⟨269, false, (485437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [66, 25, 53, 102, 52, 95], ⟨346, true, (110479/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (110479/1000000)⟩, ⟨269, false, (485437/1000000)⟩, ⟨126, false, (249523/500000)⟩, ⟨56, false, (293593/500000)⟩, ⟨237, true, (159013/1000000)⟩, ⟨568, true, (68389/500000)⟩, ⟨456, true, (25261/200000)⟩, ⟨578, true, (198659/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (110479/1000000)⟩, ⟨269, false, (485437/1000000)⟩, ⟨126, false, (249523/500000)⟩, ⟨56, false, (293593/500000)⟩, ⟨237, true, (159013/1000000)⟩, ⟨568, true, (68389/500000)⟩, ⟨456, true, (25261/200000)⟩, ⟨578, true, (198659/1000000)⟩, ⟨378, false, (86487/200000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨79, true, (54101/500000)⟩, ⟨37, true, (182229/1000000)⟩, ⟨179, true, (122227/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨148, true, (15309/50000)⟩, ⟨146, true, (284449/1000000)⟩, ⟨268, false, (453567/1000000)⟩, ⟨269, true, (35399/125000)⟩, ⟨278, true, (293431/1000000)⟩, ⟨247, true, (288641/1000000)⟩, ⟨247, false, (293493/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨467, true, (98449/1000000)⟩, ⟨267, true, (12149/125000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨689, true, (17467/125000)⟩, ⟨136, true, (8711/62500)⟩, ⟨59, true, (10859/100000)⟩, ⟨248, true, (57329/500000)⟩, ⟨489, true, (114051/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 15, 16, 19, 20, 22, 25, 26, 27, 28, 29, 31, 32, 34, 37, 40, 41, 43, 44, 45, 48, 49, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 73, 74, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [44, 17, 33, 72, 71, 14], ⟨469, true, (14927/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 58, 28, 22, 69, 59, 55], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [24, 27, 28, 74, 76, 66, 63], ⟨368, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [46, 2, 22, 75, 76, 18], ⟨126, true, (237837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [47, 3, 23, 76, 35, 70], ⟨268, true, (55341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [48, 4, 24, 77, 49, 19], ⟨146, false, (243347/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [49, 5, 25, 78, 49], ⟨469, false, (500303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [50, 6, 26, 79, 49, 43], ⟨169, false, (95693/200000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (95693/200000)⟩, ⟨469, false, (500303/1000000)⟩, ⟨146, false, (243347/500000)⟩, ⟨268, true, (55341/500000)⟩, ⟨126, true, (237837/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨469, true, (14927/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [9, 57, 75, 34, 26, 49], ⟨278, false, (627551/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 58, 76, 35, 32, 15, 67], ⟨457, true, (136903/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [11, 59, 77, 36, 76, 38], ⟨789, true, (159727/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 61, 6, 37, 34, 1, 70], ⟨456, true, (129769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [53, 40, 31, 7, 95, 36, 90], ⟨16, true, (162841/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [54, 2, 80, 33, 54], ⟨278, false, (77971/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [22, 64, 11, 77, 25, 90], ⟨67, true, (12399/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [23, 65, 12, 78, 89, 1], ⟨268, false, (335471/1000000)⟩⟩]
def state10 : List Endpoint := [⟨268, false, (335471/1000000)⟩, ⟨67, true, (12399/125000)⟩, ⟨278, false, (77971/125000)⟩, ⟨16, true, (162841/1000000)⟩, ⟨456, true, (129769/1000000)⟩, ⟨789, true, (159727/1000000)⟩, ⟨457, true, (136903/1000000)⟩, ⟨278, false, (627551/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [24, 66, 13, 79, 55, 50], ⟨568, false, (193647/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [11, 70, 42, 74, 82, 46], ⟨137, true, (31849/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, false⟩, [10, 67, 30, 71, 91, 90, 89], ⟨247, true, (163317/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [11, 68, 31, 72, 15, 38], ⟨267, true, (101273/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [12, 69, 32, 73, 37, 19], ⟨467, true, (10171/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [13, 70, 33, 74, 37, 77, 53], ⟨478, true, (138527/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [14, 71, 34, 75, 58, 15], ⟨479, false, (198003/500000)⟩⟩, ⟨.polynomial 53, [34, 33, 83], ⟨39, true, (383431/1000000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (383431/1000000)⟩, ⟨479, false, (198003/500000)⟩, ⟨478, true, (138527/1000000)⟩, ⟨467, true, (10171/100000)⟩, ⟨267, true, (101273/1000000)⟩, ⟨247, true, (163317/500000)⟩, ⟨137, true, (31849/200000)⟩, ⟨568, false, (193647/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 54, [105, 104, 14], ⟨45, true, (322903/1000000)⟩⟩, ⟨.polynomial 0, [71, 105, 32], ⟨78, false, (146209/250000)⟩⟩, ⟨.polynomial 55, [13, 103, 78], ⟨18, true, (348841/1000000)⟩⟩, ⟨.polynomial 56, [12, 104, 77], ⟨78, true, (35649/125000)⟩⟩, ⟨.polynomial 57, [32, 95, 88], ⟨239, true, (345013/1000000)⟩⟩, ⟨.polynomial 58, [101, 99, 17], ⟨245, true, (315769/1000000)⟩⟩, ⟨.polynomial 59, [100, 25, 35], ⟨258, true, (17023/50000)⟩⟩, ⟨.polynomial 60, [100, 98, 29], ⟨259, true, (59747/200000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (59747/200000)⟩, ⟨258, true, (17023/50000)⟩, ⟨245, true, (315769/1000000)⟩, ⟨239, true, (345013/1000000)⟩, ⟨78, true, (35649/125000)⟩, ⟨18, true, (348841/1000000)⟩, ⟨78, false, (146209/250000)⟩, ⟨45, true, (322903/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (59747/200000)⟩, ⟨258, true, (17023/50000)⟩, ⟨245, true, (315769/1000000)⟩, ⟨239, true, (345013/1000000)⟩, ⟨78, true, (35649/125000)⟩, ⟨18, true, (348841/1000000)⟩, ⟨78, false, (146209/250000)⟩, ⟨45, true, (322903/1000000)⟩, ⟨39, true, (383431/1000000)⟩, ⟨479, false, (198003/500000)⟩, ⟨478, true, (138527/1000000)⟩, ⟨467, true, (10171/100000)⟩, ⟨267, true, (101273/1000000)⟩, ⟨247, true, (163317/500000)⟩, ⟨137, true, (31849/200000)⟩, ⟨568, false, (193647/500000)⟩, ⟨268, false, (335471/1000000)⟩, ⟨789, true, (159727/1000000)⟩, ⟨457, true, (136903/1000000)⟩, ⟨469, false, (500303/1000000)⟩, ⟨146, false, (243347/500000)⟩, ⟨268, true, (55341/500000)⟩, ⟨126, true, (237837/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨469, true, (14927/62500)⟩, ⟨346, true, (110479/1000000)⟩, ⟨269, false, (485437/1000000)⟩, ⟨126, false, (249523/500000)⟩, ⟨56, false, (293593/500000)⟩, ⟨237, true, (159013/1000000)⟩, ⟨578, true, (198659/1000000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨179, true, (122227/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨689, true, (17467/125000)⟩, ⟨59, true, (10859/100000)⟩, ⟨248, true, (57329/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 44, 45, 46, 60, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [22, 21, 56], ⟨128, true, (441519/1000000)⟩⟩, ⟨.polynomial 62, [13, 70, 54], ⟨269, true, (287273/1000000)⟩⟩, ⟨.polynomial 63, [28, 66, 27], ⟨349, true, (442311/1000000)⟩⟩, ⟨.polynomial 64, [17, 66, 36], ⟨139, true, (46809/125000)⟩⟩, ⟨.polynomial 65, [69, 27, 58], ⟨378, true, (308469/1000000)⟩⟩, ⟨.polynomial 66, [28, 69, 41], ⟨389, true, (71041/200000)⟩⟩, ⟨.polynomial 67, [66, 17, 63], ⟨146, true, (28771/100000)⟩⟩, ⟨.polynomial 68, [67, 17, 62], ⟨148, true, (324527/1000000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (324527/1000000)⟩, ⟨146, true, (28771/100000)⟩, ⟨389, true, (71041/200000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨139, true, (46809/125000)⟩, ⟨349, true, (442311/1000000)⟩, ⟨269, true, (287273/1000000)⟩, ⟨128, true, (441519/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [67, 39, 63], ⟨158, true, (384659/1000000)⟩⟩, ⟨.polynomial 70, [66, 42, 62], ⟨169, true, (308227/1000000)⟩⟩, ⟨.polynomial 71, [65, 43, 27], ⟨189, true, (187477/500000)⟩⟩, ⟨.polynomial 72, [90, 89, 48, 16, 60], ⟨15, true, (58427/500000)⟩⟩, ⟨.polynomial 5, [92, 88, 49, 16, 62], ⟨79, true, (108969/1000000)⟩⟩, ⟨.polynomial 73, [88, 85, 16, 51, 58], ⟨234, true, (118769/1000000)⟩⟩, ⟨.polynomial 74, [76, 49, 75, 6, 48], ⟨489, true, (137611/1000000)⟩⟩, ⟨.polynomial 75, [22, 73, 3, 76, 49], ⟨59, true, (133651/1000000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (133651/1000000)⟩, ⟨489, true, (137611/1000000)⟩, ⟨234, true, (118769/1000000)⟩, ⟨79, true, (108969/1000000)⟩, ⟨15, true, (58427/500000)⟩, ⟨189, true, (187477/500000)⟩, ⟨169, true, (308227/1000000)⟩, ⟨158, true, (384659/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [78, 74, 77, 7, 50], ⟨589, true, (14517/100000)⟩⟩, ⟨.polynomial 77, [96, 71, 94, 48, 23], ⟨568, true, (141949/1000000)⟩⟩, ⟨.polynomial 16, [93, 3, 86, 84, 59], ⟨248, true, (118001/1000000)⟩⟩, ⟨.polynomial 21, [9, 5, 83, 93, 15, 92, 66], ⟨136, true, (31027/200000)⟩⟩, ⟨.polynomial 22, [76, 92, 9, 93, 10, 1, 68], ⟨689, true, (38729/250000)⟩⟩, ⟨.polynomial 78, [22, 84, 4, 51, 21, 16, 66], ⟨357, true, (41899/250000)⟩⟩, ⟨.polynomial 79, [76, 30, 26, 86, 99, 85, 63], ⟨67, true, (10807/100000)⟩⟩, ⟨.polynomial 24, [16, 86, 80, 20, 83, 87, 65], ⟨467, true, (6933/62500)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (6933/62500)⟩, ⟨67, true, (10807/100000)⟩, ⟨357, true, (41899/250000)⟩, ⟨689, true, (38729/250000)⟩, ⟨136, true, (31027/200000)⟩, ⟨248, true, (118001/1000000)⟩, ⟨568, true, (141949/1000000)⟩, ⟨589, true, (14517/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [84, 18, 79, 21, 16, 87, 66], ⟨478, true, (151231/1000000)⟩⟩, ⟨.polynomial 80, [30, 49, 14, 105, 103, 56, 74], ⟨157, true, (105731/1000000)⟩⟩, ⟨.polynomial 27, [99, 59, 24, 86, 98, 83, 45], ⟨127, true, (102563/500000)⟩⟩, ⟨.polynomial 81, [80, 26, 96, 83, 25, 82, 66], ⟨267, true, (110763/1000000)⟩⟩, ⟨.polynomial 28, [107, 81, 11, 5, 12, 82, 77], ⟨567, true, (26429/250000)⟩⟩, ⟨.polynomial 82, [111, 83, 7, 106, 109, 52, 44], ⟨37, true, (49589/250000)⟩⟩, ⟨.polynomial 83, [104, 83, 23, 99, 103, 63, 39], ⟨126, true, (129627/500000)⟩⟩, ⟨.polynomial 83, [105, 84, 24, 100, 104, 64, 59], ⟨479, true, (51431/250000)⟩⟩]
def state16 : List Endpoint := [⟨479, true, (51431/250000)⟩, ⟨126, true, (129627/500000)⟩, ⟨37, true, (49589/250000)⟩, ⟨567, true, (26429/250000)⟩, ⟨267, true, (110763/1000000)⟩, ⟨127, true, (102563/500000)⟩, ⟨157, true, (105731/1000000)⟩, ⟨478, true, (151231/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨479, true, (51431/250000)⟩, ⟨126, true, (129627/500000)⟩, ⟨37, true, (49589/250000)⟩, ⟨567, true, (26429/250000)⟩, ⟨267, true, (110763/1000000)⟩, ⟨127, true, (102563/500000)⟩, ⟨157, true, (105731/1000000)⟩, ⟨478, true, (151231/1000000)⟩, ⟨467, true, (6933/62500)⟩, ⟨67, true, (10807/100000)⟩, ⟨689, true, (38729/250000)⟩, ⟨136, true, (31027/200000)⟩, ⟨248, true, (118001/1000000)⟩, ⟨568, true, (141949/1000000)⟩, ⟨589, true, (14517/100000)⟩, ⟨59, true, (133651/1000000)⟩, ⟨234, true, (118769/1000000)⟩, ⟨79, true, (108969/1000000)⟩, ⟨169, true, (308227/1000000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨245, true, (315769/1000000)⟩, ⟨239, true, (345013/1000000)⟩, ⟨18, true, (348841/1000000)⟩, ⟨45, true, (322903/1000000)⟩, ⟨247, true, (163317/500000)⟩, ⟨268, false, (335471/1000000)⟩, ⟨789, true, (159727/1000000)⟩, ⟨457, true, (136903/1000000)⟩, ⟨146, false, (243347/500000)⟩, ⟨269, false, (485437/1000000)⟩, ⟨56, false, (293593/500000)⟩, ⟨357, false, (492341/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 22, 27, 32, 34, 35, 37, 39, 45, 48, 49, 50, 52, 59, 61, 64, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 84, [9, 71, 49], ⟨78, true, (29407/100000)⟩⟩, ⟨.polynomial 35, [72, 45, 11], ⟨69, false, (628579/1000000)⟩⟩, ⟨.polynomial 85, [44, 65, 2], ⟨247, false, (577771/1000000)⟩⟩, ⟨.polynomial 43, [7, 66, 51], ⟨269, true, (296763/1000000)⟩⟩, ⟨.polynomial 45, [58, 12, 56], ⟨146, true, (9279/31250)⟩⟩, ⟨.polynomial 46, [59, 12, 55], ⟨148, true, (337231/1000000)⟩⟩, ⟨.polynomial 49, [24, 36], ⟨129, true, (80983/500000)⟩⟩, ⟨.polynomial 50, [26, 39], ⟨358, true, (160011/1000000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (160011/1000000)⟩, ⟨129, true, (80983/500000)⟩, ⟨148, true, (337231/1000000)⟩, ⟨146, true, (9279/31250)⟩, ⟨269, true, (296763/1000000)⟩, ⟨247, false, (577771/1000000)⟩, ⟨69, false, (628579/1000000)⟩, ⟨78, true, (29407/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [26, 37], ⟨149, true, (161587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 66, 26, 11, 82, 1, 23], ⟨578, true, (51977/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 13, 19, 84, 82, 63, 28], ⟨179, true, (7943/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [56, 1, 10, 85, 56], ⟨78, false, (575587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [57, 2, 11, 86, 27, 82], ⟨79, true, (118477/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 3, 12, 87, 60, 51], ⟨378, false, (431907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [59, 4, 13, 88, 59], ⟨578, false, (19577/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [13, 63, 2, 24, 88, 28, 29], ⟨578, true, (11209/50000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (11209/50000)⟩, ⟨578, false, (19577/40000)⟩, ⟨378, false, (431907/1000000)⟩, ⟨79, true, (118477/1000000)⟩, ⟨78, false, (575587/1000000)⟩, ⟨179, true, (7943/62500)⟩, ⟨578, true, (51977/250000)⟩, ⟨149, true, (161587/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 65, 87, 25, 40, 44, 72], ⟨456, true, (137239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [5, 66, 88, 26, 90, 1], ⟨568, true, (74177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 45, 5, 17, 96, 87, 40], ⟨237, true, (11097/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [62, 14, 20, 86, 62], ⟨126, false, (486567/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [63, 15, 21, 87, 62, 13], ⟨269, false, (469381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 16, 22, 88, 37, 82], ⟨346, true, (113871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [65, 17, 23, 89, 88, 13], ⟨469, true, (1009/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 77, 28, 48, 43, 78, 76], ⟨579, true, (114829/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (114829/1000000)⟩, ⟨469, true, (1009/4000)⟩, ⟨346, true, (113871/1000000)⟩, ⟨269, false, (469381/1000000)⟩, ⟨126, false, (486567/1000000)⟩, ⟨237, true, (11097/62500)⟩, ⟨568, true, (74177/500000)⟩, ⟨456, true, (137239/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [21, 32, 28, 91, 93, 84, 43], ⟨368, true, (63841/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 2, 21, 92, 37, 87], ⟨268, true, (113589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [68, 3, 22, 93, 69, 17], ⟨146, false, (234793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [69, 4, 23, 94, 69], ⟨469, false, (121683/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [70, 5, 24, 95, 69, 63], ⟨169, false, (238369/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [8, 77, 92, 33, 55, 69], ⟨278, false, (595637/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 78, 93, 34, 51, 13, 85], ⟨457, true, (145903/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 79, 94, 35, 93, 41], ⟨789, true, (84099/500000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (84099/500000)⟩, ⟨457, true, (145903/1000000)⟩, ⟨278, false, (595637/1000000)⟩, ⟨169, false, (238369/500000)⟩, ⟨469, false, (121683/250000)⟩, ⟨146, false, (234793/500000)⟩, ⟨268, true, (113589/1000000)⟩, ⟨368, true, (63841/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 81, 6, 36, 53, 1, 88], ⟨456, true, (13787/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [73, 43, 29, 7, 110, 56, 105], ⟨16, true, (89811/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [20, 83, 9, 93, 72, 19], ⟨568, false, (37857/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 87, 43, 89, 96, 46], ⟨137, true, (21021/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [9, 88, 44, 90, 71, 8], ⟨479, false, (96243/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, false⟩, [8, 85, 26, 89, 105, 104, 103], ⟨247, true, (8187/25000)⟩⟩, ⟨.polynomial 53, [40, 25, 95], ⟨39, true, (409833/1000000)⟩⟩, ⟨.polynomial 54, [114, 113, 8], ⟨45, true, (331903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨45, true, (331903/1000000)⟩, ⟨39, true, (409833/1000000)⟩, ⟨247, true, (8187/25000)⟩, ⟨479, false, (96243/250000)⟩, ⟨137, true, (21021/125000)⟩, ⟨568, false, (37857/100000)⟩, ⟨16, true, (89811/500000)⟩, ⟨456, true, (13787/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨45, true, (331903/1000000)⟩, ⟨39, true, (409833/1000000)⟩, ⟨247, true, (8187/25000)⟩, ⟨479, false, (96243/250000)⟩, ⟨137, true, (21021/125000)⟩, ⟨568, false, (37857/100000)⟩, ⟨16, true, (89811/500000)⟩, ⟨456, true, (13787/100000)⟩, ⟨789, true, (84099/500000)⟩, ⟨457, true, (145903/1000000)⟩, ⟨469, false, (121683/250000)⟩, ⟨146, false, (234793/500000)⟩, ⟨268, true, (113589/1000000)⟩, ⟨368, true, (63841/500000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨469, true, (1009/4000)⟩, ⟨346, true, (113871/1000000)⟩, ⟨269, false, (469381/1000000)⟩, ⟨126, false, (486567/1000000)⟩, ⟨237, true, (11097/62500)⟩, ⟨568, true, (74177/500000)⟩, ⟨578, true, (11209/50000)⟩, ⟨79, true, (118477/1000000)⟩, ⟨179, true, (7943/62500)⟩, ⟨149, true, (161587/1000000)⟩, ⟨148, true, (337231/1000000)⟩, ⟨146, true, (9279/31250)⟩, ⟨269, true, (296763/1000000)⟩, ⟨247, false, (577771/1000000)⟩, ⟨78, true, (29407/100000)⟩, ⟨126, true, (129627/500000)⟩, ⟨157, true, (105731/1000000)⟩, ⟨689, true, (38729/250000)⟩, ⟨248, true, (118001/1000000)⟩, ⟨59, true, (133651/1000000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 31, 34, 35, 36, 37, 39, 41, 46, 50, 52, 55, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 0, [48, 76, 21], ⟨78, false, (111863/200000)⟩⟩, ⟨.polynomial 55, [7, 74, 54], ⟨18, true, (182811/500000)⟩⟩, ⟨.polynomial 57, [21, 67, 61], ⟨239, true, (11361/31250)⟩⟩, ⟨.polynomial 58, [72, 70, 10], ⟨245, true, (32387/100000)⟩⟩, ⟨.polynomial 59, [71, 16, 24], ⟨258, true, (354943/1000000)⟩⟩, ⟨.polynomial 60, [71, 70, 19], ⟨259, true, (300829/1000000)⟩⟩, ⟨.polynomial 61, [36, 18, 59], ⟨128, true, (465843/1000000)⟩⟩, ⟨.polynomial 63, [23, 67, 22], ⟨349, true, (459121/1000000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (459121/1000000)⟩, ⟨128, true, (465843/1000000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨258, true, (354943/1000000)⟩, ⟨245, true, (32387/100000)⟩, ⟨239, true, (11361/31250)⟩, ⟨18, true, (182811/500000)⟩, ⟨78, false, (111863/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [12, 67, 31], ⟨139, true, (12133/31250)⟩⟩, ⟨.polynomial 65, [70, 22, 60], ⟨378, true, (156841/500000)⟩⟩, ⟨.polynomial 66, [23, 70, 42], ⟨389, true, (187799/500000)⟩⟩, ⟨.polynomial 69, [42, 32, 63], ⟨158, true, (422911/1000000)⟩⟩, ⟨.polynomial 70, [66, 35, 62], ⟨169, true, (4892/15625)⟩⟩, ⟨.polynomial 71, [65, 36, 21], ⟨189, true, (194143/500000)⟩⟩, ⟨.polynomial 72, [89, 88, 48, 12, 61], ⟨15, true, (129387/1000000)⟩⟩, ⟨.polynomial 73, [86, 83, 12, 48, 58], ⟨234, true, (6129/50000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (6129/50000)⟩, ⟨15, true, (129387/1000000)⟩, ⟨189, true, (194143/500000)⟩, ⟨169, true, (4892/15625)⟩, ⟨158, true, (422911/1000000)⟩, ⟨389, true, (187799/500000)⟩, ⟨378, true, (156841/500000)⟩, ⟨139, true, (12133/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 10, [0, 41, 86, 78, 58], ⟨248, true, (120799/1000000)⟩⟩, ⟨.polynomial 86, [13, 41, 87, 74, 62], ⟨145, true, (133343/1000000)⟩⟩, ⟨.polynomial 75, [18, 73, 3, 75, 54], ⟨59, true, (28039/200000)⟩⟩, ⟨.polynomial 76, [77, 74, 76, 7, 55], ⟨589, true, (39199/250000)⟩⟩, ⟨.polynomial 77, [95, 71, 93, 41, 19], ⟨568, true, (15267/100000)⟩⟩, ⟨.polynomial 21, [8, 5, 81, 91, 12, 90, 66], ⟨136, true, (79309/500000)⟩⟩, ⟨.polynomial 87, [73, 90, 30, 91, 72, 5, 50], ⟨689, true, (79113/500000)⟩⟩, ⟨.polynomial 78, [18, 82, 3, 42, 17, 13, 66], ⟨357, true, (44271/250000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (44271/250000)⟩, ⟨689, true, (79113/500000)⟩, ⟨136, true, (79309/500000)⟩, ⟨568, true, (15267/100000)⟩, ⟨589, true, (39199/250000)⟩, ⟨59, true, (28039/200000)⟩, ⟨145, true, (133343/1000000)⟩, ⟨248, true, (120799/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 79, [75, 25, 53, 84, 97, 83, 63], ⟨67, true, (28269/250000)⟩⟩, ⟨.polynomial 24, [51, 84, 79, 17, 81, 85, 65], ⟨467, true, (114437/1000000)⟩⟩, ⟨.polynomial 25, [82, 15, 78, 18, 51, 85, 66], ⟨478, true, (78979/500000)⟩⟩, ⟨.polynomial 80, [25, 41, 13, 103, 101, 48, 74], ⟨157, true, (22577/200000)⟩⟩, ⟨.polynomial 27, [97, 51, 55, 84, 96, 82, 38], ⟨127, true, (53397/250000)⟩⟩, ⟨.polynomial 81, [79, 22, 94, 82, 56, 81, 66], ⟨267, true, (2883/25000)⟩⟩, ⟨.polynomial 28, [105, 80, 10, 5, 11, 81, 77], ⟨567, true, (5437/50000)⟩⟩, ⟨.polynomial 82, [109, 82, 7, 104, 107, 44, 36], ⟨37, true, (103269/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (103269/500000)⟩, ⟨567, true, (5437/50000)⟩, ⟨267, true, (2883/25000)⟩, ⟨127, true, (53397/250000)⟩, ⟨157, true, (22577/200000)⟩, ⟨478, true, (78979/500000)⟩, ⟨467, true, (114437/1000000)⟩, ⟨67, true, (28269/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, true, (103269/500000)⟩, ⟨567, true, (5437/50000)⟩, ⟨267, true, (2883/25000)⟩, ⟨127, true, (53397/250000)⟩, ⟨157, true, (22577/200000)⟩, ⟨478, true, (78979/500000)⟩, ⟨467, true, (114437/1000000)⟩, ⟨67, true, (28269/250000)⟩, ⟨689, true, (79113/500000)⟩, ⟨136, true, (79309/500000)⟩, ⟨568, true, (15267/100000)⟩, ⟨589, true, (39199/250000)⟩, ⟨59, true, (28039/200000)⟩, ⟨145, true, (133343/1000000)⟩, ⟨248, true, (120799/1000000)⟩, ⟨234, true, (6129/50000)⟩, ⟨169, true, (4892/15625)⟩, ⟨378, true, (156841/500000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨245, true, (32387/100000)⟩, ⟨239, true, (11361/31250)⟩, ⟨18, true, (182811/500000)⟩, ⟨78, false, (111863/200000)⟩, ⟨45, true, (331903/1000000)⟩, ⟨247, true, (8187/25000)⟩, ⟨479, false, (96243/250000)⟩, ⟨789, true, (84099/500000)⟩, ⟨457, true, (145903/1000000)⟩, ⟨146, false, (234793/500000)⟩, ⟨269, false, (469381/1000000)⟩, ⟨126, false, (486567/1000000)⟩, ⟨578, true, (11209/50000)⟩, ⟨79, true, (118477/1000000)⟩, ⟨179, true, (7943/62500)⟩, ⟨146, true, (9279/31250)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 26, 28, 29, 30, 31, 32, 34, 35, 40, 41, 43, 49, 50, 53, 54, 55, 58, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [69, 49, 34, 64, 68, 33, 25], ⟨126, true, (54017/200000)⟩⟩, ⟨.polynomial 83, [70, 50, 35, 65, 69, 34, 31], ⟨479, true, (53423/250000)⟩⟩, ⟨.polynomial 84, [9, 74, 52], ⟨78, true, (74769/250000)⟩⟩, ⟨.polynomial 88, [10, 35, 52], ⟨69, true, (324553/1000000)⟩⟩, ⟨.polynomial 35, [76, 50, 12], ⟨69, false, (625269/1000000)⟩⟩, ⟨.polynomial 85, [49, 69, 3], ⟨247, false, (569803/1000000)⟩⟩, ⟨.polynomial 43, [8, 70, 55], ⟨269, true, (7533/25000)⟩⟩, ⟨.polynomial 45, [62, 13, 60], ⟨146, true, (300437/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (300437/1000000)⟩, ⟨269, true, (7533/25000)⟩, ⟨247, false, (569803/1000000)⟩, ⟨69, false, (625269/1000000)⟩, ⟨69, true, (324553/1000000)⟩, ⟨78, true, (74769/250000)⟩, ⟨479, true, (53423/250000)⟩, ⟨126, true, (54017/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [63, 13, 59], ⟨148, true, (171979/500000)⟩⟩, ⟨.polynomial 49, [25, 38], ⟨129, true, (84717/500000)⟩⟩, ⟨.polynomial 51, [26, 38], ⟨149, true, (169371/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨134, false, (866657/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [47, 13, 19, 87, 85, 66, 28], ⟨179, true, (63929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [60, 44, 10, 88, 25, 84], ⟨79, true, (121473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 45, 11, 89, 62, 55], ⟨378, false, (107933/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [62, 46, 12, 90, 62], ⟨578, false, (484419/1000000)⟩⟩]
def state27 : List Endpoint := [⟨578, false, (484419/1000000)⟩, ⟨378, false, (107933/250000)⟩, ⟨79, true, (121473/1000000)⟩, ⟨179, true, (63929/500000)⟩, ⟨134, false, (866657/1000000)⟩, ⟨149, true, (169371/1000000)⟩, ⟨129, true, (84717/500000)⟩, ⟨148, true, (171979/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 65, 2, 23, 90, 26, 27], ⟨578, true, (233931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 67, 89, 24, 40, 44, 74], ⟨456, true, (141519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [40, 68, 90, 25, 92, 1], ⟨568, true, (154291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 27, 15, 91, 98, 89, 39], ⟨236, true, (60853/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 46, 6, 17, 99, 90, 40], ⟨237, true, (185317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 13, 20, 89, 65, 11], ⟨269, false, (11627/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 14, 21, 90, 37, 84], ⟨346, true, (115653/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [68, 15, 22, 91, 90, 12], ⟨469, true, (127927/500000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (127927/500000)⟩, ⟨346, true, (115653/1000000)⟩, ⟨269, false, (11627/25000)⟩, ⟨237, true, (185317/1000000)⟩, ⟨236, true, (60853/500000)⟩, ⟨568, true, (154291/1000000)⟩, ⟨456, true, (141519/1000000)⟩, ⟨578, true, (233931/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 79, 27, 48, 42, 80, 78], ⟨579, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 31, 27, 93, 95, 86, 42], ⟨368, true, (64509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [70, 2, 19, 94, 40, 89], ⟨268, true, (28791/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 3, 20, 95, 72, 16], ⟨146, false, (464203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [72, 4, 21, 96, 72], ⟨469, false, (19287/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [73, 5, 22, 97, 72, 67], ⟨169, false, (238079/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 79, 94, 32, 49, 12, 86], ⟨457, true, (37217/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 80, 95, 33, 94, 39], ⟨789, true, (34083/200000)⟩⟩]
def state29 : List Endpoint := [⟨789, true, (34083/200000)⟩, ⟨457, true, (37217/250000)⟩, ⟨169, false, (238079/500000)⟩, ⟨469, false, (19287/40000)⟩, ⟨146, false, (464203/1000000)⟩, ⟨268, true, (28791/250000)⟩, ⟨368, true, (64509/500000)⟩, ⟨579, true, (115051/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [74, 40, 25, 5, 110, 53, 105], ⟨16, true, (186721/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [18, 83, 7, 93, 74, 17], ⟨568, false, (93919/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [6, 87, 40, 89, 96, 43], ⟨137, true, (2669/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [7, 88, 41, 90, 73, 6], ⟨479, false, (381099/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, false⟩, [6, 85, 23, 89, 105, 104, 103], ⟨247, true, (163883/500000)⟩⟩, ⟨.polynomial 53, [37, 23, 95], ⟨39, true, (421011/1000000)⟩⟩, ⟨.polynomial 54, [114, 113, 7], ⟨45, true, (83717/250000)⟩⟩, ⟨.polynomial 0, [86, 114, 22], ⟨78, false, (137391/250000)⟩⟩]
def state30 : List Endpoint := [⟨78, false, (137391/250000)⟩, ⟨45, true, (83717/250000)⟩, ⟨39, true, (421011/1000000)⟩, ⟨247, true, (163883/500000)⟩, ⟨479, false, (381099/1000000)⟩, ⟨137, true, (2669/15625)⟩, ⟨568, false, (93919/250000)⟩, ⟨16, true, (186721/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨78, false, (137391/250000)⟩, ⟨45, true, (83717/250000)⟩, ⟨39, true, (421011/1000000)⟩, ⟨247, true, (163883/500000)⟩, ⟨479, false, (381099/1000000)⟩, ⟨137, true, (2669/15625)⟩, ⟨568, false, (93919/250000)⟩, ⟨16, true, (186721/1000000)⟩, ⟨789, true, (34083/200000)⟩, ⟨457, true, (37217/250000)⟩, ⟨469, false, (19287/40000)⟩, ⟨146, false, (464203/1000000)⟩, ⟨268, true, (28791/250000)⟩, ⟨368, true, (64509/500000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨469, true, (127927/500000)⟩, ⟨346, true, (115653/1000000)⟩, ⟨269, false, (11627/25000)⟩, ⟨237, true, (185317/1000000)⟩, ⟨236, true, (60853/500000)⟩, ⟨568, true, (154291/1000000)⟩, ⟨456, true, (141519/1000000)⟩, ⟨578, true, (233931/1000000)⟩, ⟨79, true, (121473/1000000)⟩, ⟨179, true, (63929/500000)⟩, ⟨134, false, (866657/1000000)⟩, ⟨149, true, (169371/1000000)⟩, ⟨148, true, (171979/500000)⟩, ⟨146, true, (300437/1000000)⟩, ⟨269, true, (7533/25000)⟩, ⟨247, false, (569803/1000000)⟩, ⟨78, true, (74769/250000)⟩, ⟨126, true, (54017/200000)⟩, ⟨157, true, (22577/200000)⟩, ⟨689, true, (79113/500000)⟩, ⟨136, true, (79309/500000)⟩, ⟨59, true, (28039/200000)⟩, ⟨248, true, (120799/1000000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 34, 37, 39, 44, 48, 49, 52, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [7, 75, 55], ⟨18, true, (372721/1000000)⟩⟩, ⟨.polynomial 57, [19, 68, 62], ⟨239, true, (371317/1000000)⟩⟩, ⟨.polynomial 58, [73, 71, 23], ⟨245, true, (327519/1000000)⟩⟩, ⟨.polynomial 59, [72, 15, 23], ⟨258, true, (72491/200000)⟩⟩, ⟨.polynomial 60, [72, 71, 18], ⟨259, true, (301051/1000000)⟩⟩, ⟨.polynomial 61, [37, 17, 60], ⟨128, true, (478249/1000000)⟩⟩, ⟨.polynomial 63, [22, 68, 21], ⟨349, true, (464507/1000000)⟩⟩, ⟨.polynomial 89, [42, 20, 62], ⟨138, true, (95159/250000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (95159/250000)⟩, ⟨349, true, (464507/1000000)⟩, ⟨128, true, (478249/1000000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨258, true, (72491/200000)⟩, ⟨245, true, (327519/1000000)⟩, ⟨239, true, (371317/1000000)⟩, ⟨18, true, (372721/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 65, [71, 21, 61], ⟨378, true, (157509/500000)⟩⟩, ⟨.polynomial 66, [22, 71, 43], ⟨389, true, (95061/250000)⟩⟩, ⟨.polynomial 69, [43, 32, 64], ⟨158, true, (54977/125000)⟩⟩, ⟨.polynomial 70, [67, 35, 63], ⟨169, true, (156929/500000)⟩⟩, ⟨.polynomial 71, [66, 36, 20], ⟨189, true, (391273/1000000)⟩⟩, ⟨.polynomial 72, [90, 89, 49, 12, 62], ⟨15, true, (133253/1000000)⟩⟩, ⟨.polynomial 73, [87, 84, 12, 51, 59], ⟨234, true, (124811/1000000)⟩⟩, ⟨.polynomial 10, [0, 42, 87, 79, 40], ⟨248, true, (124007/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (124007/1000000)⟩, ⟨234, true, (124811/1000000)⟩, ⟨15, true, (133253/1000000)⟩, ⟨189, true, (391273/1000000)⟩, ⟨169, true, (156929/500000)⟩, ⟨158, true, (54977/125000)⟩, ⟨389, true, (95061/250000)⟩, ⟨378, true, (157509/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 86, [13, 42, 88, 75, 63], ⟨145, true, (5477/40000)⟩⟩, ⟨.polynomial 75, [18, 74, 3, 76, 56], ⟨59, true, (2223/15625)⟩⟩, ⟨.polynomial 76, [78, 75, 77, 7, 57], ⟨589, true, (80967/500000)⟩⟩, ⟨.polynomial 77, [96, 72, 94, 41, 19], ⟨568, true, (157029/1000000)⟩⟩, ⟨.polynomial 90, [76, 5, 83, 92, 25, 91, 50], ⟨136, true, (161521/1000000)⟩⟩, ⟨.polynomial 87, [74, 91, 29, 92, 73, 5, 51], ⟨689, true, (40331/250000)⟩⟩, ⟨.polynomial 91, [49, 41, 14, 93, 86, 54, 47], ⟨268, true, (11813/100000)⟩⟩, ⟨.polynomial 78, [19, 84, 4, 41, 18, 14, 68], ⟨357, true, (36179/200000)⟩⟩]
def state33 : List Endpoint := [⟨357, true, (36179/200000)⟩, ⟨268, true, (11813/100000)⟩, ⟨689, true, (40331/250000)⟩, ⟨136, true, (161521/1000000)⟩, ⟨568, true, (157029/1000000)⟩, ⟨589, true, (80967/500000)⟩, ⟨59, true, (2223/15625)⟩, ⟨145, true, (5477/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [77, 26, 55, 86, 99, 85, 66], ⟨67, true, (28843/250000)⟩⟩, ⟨.polynomial 24, [53, 86, 81, 18, 83, 87, 68], ⟨467, true, (23127/200000)⟩⟩, ⟨.polynomial 25, [84, 16, 80, 19, 53, 87, 69], ⟨478, true, (160217/1000000)⟩⟩, ⟨.polynomial 80, [26, 41, 14, 105, 103, 49, 76], ⟨157, true, (115261/1000000)⟩⟩, ⟨.polynomial 27, [99, 52, 57, 86, 98, 84, 38], ⟨127, true, (108317/500000)⟩⟩, ⟨.polynomial 81, [81, 23, 96, 84, 58, 83, 69], ⟨267, true, (117607/1000000)⟩⟩, ⟨.polynomial 28, [107, 82, 11, 5, 12, 83, 79], ⟨567, true, (110047/1000000)⟩⟩, ⟨.polynomial 82, [111, 84, 7, 106, 109, 44, 37], ⟨37, true, (209403/1000000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (209403/1000000)⟩, ⟨567, true, (110047/1000000)⟩, ⟨267, true, (117607/1000000)⟩, ⟨127, true, (108317/500000)⟩, ⟨157, true, (115261/1000000)⟩, ⟨478, true, (160217/1000000)⟩, ⟨467, true, (23127/200000)⟩, ⟨67, true, (28843/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨37, true, (209403/1000000)⟩, ⟨567, true, (110047/1000000)⟩, ⟨267, true, (117607/1000000)⟩, ⟨127, true, (108317/500000)⟩, ⟨157, true, (115261/1000000)⟩, ⟨478, true, (160217/1000000)⟩, ⟨467, true, (23127/200000)⟩, ⟨67, true, (28843/250000)⟩, ⟨268, true, (11813/100000)⟩, ⟨689, true, (40331/250000)⟩, ⟨136, true, (161521/1000000)⟩, ⟨568, true, (157029/1000000)⟩, ⟨589, true, (80967/500000)⟩, ⟨59, true, (2223/15625)⟩, ⟨145, true, (5477/40000)⟩, ⟨248, true, (124007/1000000)⟩, ⟨234, true, (124811/1000000)⟩, ⟨169, true, (156929/500000)⟩, ⟨378, true, (157509/500000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨245, true, (327519/1000000)⟩, ⟨239, true, (371317/1000000)⟩, ⟨18, true, (372721/1000000)⟩, ⟨78, false, (137391/250000)⟩, ⟨45, true, (83717/250000)⟩, ⟨247, true, (163883/500000)⟩, ⟨479, false, (381099/1000000)⟩, ⟨789, true, (34083/200000)⟩, ⟨457, true, (37217/250000)⟩, ⟨146, false, (464203/1000000)⟩, ⟨269, false, (11627/25000)⟩, ⟨578, true, (233931/1000000)⟩, ⟨79, true, (121473/1000000)⟩, ⟨179, true, (63929/500000)⟩, ⟨146, true, (300437/1000000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 27, 29, 30, 31, 32, 33, 35, 36, 40, 41, 43, 49, 54, 55, 56, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 83, [69, 49, 34, 64, 68, 33, 26], ⟨126, true, (136937/500000)⟩⟩, ⟨.polynomial 84, [8, 73, 51], ⟨78, true, (75343/250000)⟩⟩, ⟨.polynomial 88, [9, 34, 51], ⟨69, true, (65969/200000)⟩⟩, ⟨.polynomial 35, [75, 49, 12], ⟨69, false, (622171/1000000)⟩⟩, ⟨.polynomial 39, [49, 7, 59], ⟨247, false, (566861/1000000)⟩⟩, ⟨.polynomial 92, [4, 13, 57], ⟨128, true, (121251/250000)⟩⟩, ⟨.polynomial 43, [8, 70, 55], ⟨269, true, (303607/1000000)⟩⟩, ⟨.polynomial 45, [62, 13, 60], ⟨146, true, (60327/200000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (60327/200000)⟩, ⟨269, true, (303607/1000000)⟩, ⟨128, true, (121251/250000)⟩, ⟨247, false, (566861/1000000)⟩, ⟨69, false, (622171/1000000)⟩, ⟨69, true, (65969/200000)⟩, ⟨78, true, (75343/250000)⟩, ⟨126, true, (136937/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [63, 13, 59], ⟨148, true, (346217/1000000)⟩⟩, ⟨.polynomial 49, [26, 39], ⟨129, true, (17117/100000)⟩⟩, ⟨.polynomial 51, [27, 39], ⟨149, true, (171439/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨134, false, (34523/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [47, 13, 19, 87, 85, 66, 29], ⟨179, true, (6399/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [60, 44, 11, 88, 26, 84], ⟨79, true, (24511/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 45, 12, 89, 62, 55], ⟨378, false, (107913/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [62, 46, 13, 90, 62], ⟨578, false, (482123/1000000)⟩⟩]
def state36 : List Endpoint := [⟨578, false, (482123/1000000)⟩, ⟨378, false, (107913/250000)⟩, ⟨79, true, (24511/200000)⟩, ⟨179, true, (6399/50000)⟩, ⟨134, false, (34523/40000)⟩, ⟨149, true, (171439/1000000)⟩, ⟨129, true, (17117/100000)⟩, ⟨148, true, (346217/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 65, 2, 23, 90, 27, 28], ⟨578, true, (238203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [40, 67, 89, 24, 41, 45, 74], ⟨456, true, (17923/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [41, 68, 90, 25, 92, 1], ⟨568, true, (19719/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 28, 16, 91, 98, 89, 40], ⟨236, true, (12253/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 47, 6, 18, 99, 90, 41], ⟨237, true, (37739/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 13, 20, 89, 65, 11], ⟨269, false, (231849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 14, 21, 90, 38, 84], ⟨346, true, (29147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [68, 15, 22, 91, 90, 12], ⟨469, true, (128511/500000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (128511/500000)⟩, ⟨346, true, (29147/250000)⟩, ⟨269, false, (231849/500000)⟩, ⟨237, true, (37739/200000)⟩, ⟨236, true, (12253/100000)⟩, ⟨568, true, (19719/125000)⟩, ⟨456, true, (17923/125000)⟩, ⟨578, true, (238203/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 79, 27, 49, 43, 80, 78], ⟨579, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 31, 27, 93, 95, 86, 43], ⟨368, true, (8089/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 2, 19, 94, 71, 15], ⟨146, false, (461697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [71, 3, 20, 95, 71], ⟨469, false, (29993/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [72, 4, 21, 96, 71, 66], ⟨169, false, (475867/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 78, 93, 31, 49, 11, 85], ⟨457, true, (7507/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 79, 94, 32, 93, 39], ⟨789, true, (34309/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [73, 40, 24, 39, 109, 53, 104], ⟨16, true, (189891/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (189891/1000000)⟩, ⟨789, true, (34309/200000)⟩, ⟨457, true, (7507/50000)⟩, ⟨169, false, (475867/1000000)⟩, ⟨469, false, (29993/62500)⟩, ⟨146, false, (461697/1000000)⟩, ⟨368, true, (8089/62500)⟩, ⟨579, true, (4603/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [17, 82, 6, 92, 73, 16], ⟨568, false, (374349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [6, 86, 39, 88, 95, 43], ⟨137, true, (21541/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [7, 87, 40, 89, 72, 6], ⟨479, false, (1517/4000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, false⟩, [6, 84, 22, 88, 104, 103, 102], ⟨247, true, (32791/100000)⟩⟩, ⟨.polynomial 53, [36, 22, 94], ⟨39, true, (212479/500000)⟩⟩, ⟨.polynomial 54, [113, 112, 7], ⟨45, true, (16807/50000)⟩⟩, ⟨.polynomial 0, [85, 113, 21], ⟨78, false, (136323/250000)⟩⟩, ⟨.polynomial 55, [7, 111, 91], ⟨18, true, (375891/1000000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (375891/1000000)⟩, ⟨78, false, (136323/250000)⟩, ⟨45, true, (16807/50000)⟩, ⟨39, true, (212479/500000)⟩, ⟨247, true, (32791/100000)⟩, ⟨479, false, (1517/4000)⟩, ⟨137, true, (21541/125000)⟩, ⟨568, false, (374349/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨18, true, (375891/1000000)⟩, ⟨78, false, (136323/250000)⟩, ⟨45, true, (16807/50000)⟩, ⟨39, true, (212479/500000)⟩, ⟨247, true, (32791/100000)⟩, ⟨479, false, (1517/4000)⟩, ⟨137, true, (21541/125000)⟩, ⟨568, false, (374349/1000000)⟩, ⟨789, true, (34309/200000)⟩, ⟨457, true, (7507/50000)⟩, ⟨469, false, (29993/62500)⟩, ⟨146, false, (461697/1000000)⟩, ⟨368, true, (8089/62500)⟩, ⟨579, true, (4603/40000)⟩, ⟨469, true, (128511/500000)⟩, ⟨346, true, (29147/250000)⟩, ⟨269, false, (231849/500000)⟩, ⟨237, true, (37739/200000)⟩, ⟨236, true, (12253/100000)⟩, ⟨568, true, (19719/125000)⟩, ⟨456, true, (17923/125000)⟩, ⟨578, true, (238203/1000000)⟩, ⟨79, true, (24511/200000)⟩, ⟨179, true, (6399/50000)⟩, ⟨134, false, (34523/40000)⟩, ⟨149, true, (171439/1000000)⟩, ⟨148, true, (346217/1000000)⟩, ⟨146, true, (60327/200000)⟩, ⟨269, true, (303607/1000000)⟩, ⟨128, true, (121251/250000)⟩, ⟨247, false, (566861/1000000)⟩, ⟨78, true, (75343/250000)⟩, ⟨126, true, (136937/500000)⟩, ⟨157, true, (115261/1000000)⟩, ⟨268, true, (11813/100000)⟩, ⟨689, true, (40331/250000)⟩, ⟨136, true, (161521/1000000)⟩, ⟨59, true, (2223/15625)⟩, ⟨248, true, (124007/1000000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 44, 48, 49, 50, 53, 55, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 57, [17, 67, 61], ⟨239, true, (74939/200000)⟩⟩, ⟨.polynomial 58, [72, 70, 21], ⟨245, true, (41173/125000)⟩⟩, ⟨.polynomial 59, [71, 36, 21], ⟨258, true, (184441/500000)⟩⟩, ⟨.polynomial 60, [71, 70, 16], ⟨259, true, (12043/40000)⟩⟩, ⟨.polynomial 63, [19, 66, 18], ⟨349, true, (46661/100000)⟩⟩, ⟨.polynomial 89, [41, 17, 60], ⟨138, true, (76789/200000)⟩⟩, ⟨.polynomial 65, [69, 18, 59], ⟨378, true, (9857/31250)⟩⟩, ⟨.polynomial 66, [19, 69, 42], ⟨389, true, (95937/250000)⟩⟩]
def state40 : List Endpoint := [⟨389, true, (95937/250000)⟩, ⟨378, true, (9857/31250)⟩, ⟨138, true, (76789/200000)⟩, ⟨349, true, (46661/100000)⟩, ⟨259, true, (12043/40000)⟩, ⟨258, true, (184441/500000)⟩, ⟨245, true, (41173/125000)⟩, ⟨239, true, (74939/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [41, 29, 62], ⟨158, true, (6976/15625)⟩⟩, ⟨.polynomial 70, [65, 32, 61], ⟨169, true, (15699/50000)⟩⟩, ⟨.polynomial 71, [64, 33, 18], ⟨189, true, (15701/40000)⟩⟩, ⟨.polynomial 72, [88, 87, 48, 11, 60], ⟨15, true, (2693/20000)⟩⟩, ⟨.polynomial 73, [85, 82, 11, 50, 58], ⟨234, true, (15831/125000)⟩⟩, ⟨.polynomial 10, [0, 39, 85, 77, 37], ⟨248, true, (25117/200000)⟩⟩, ⟨.polynomial 86, [12, 39, 86, 73, 61], ⟨145, true, (69031/500000)⟩⟩, ⟨.polynomial 75, [17, 72, 3, 74, 55], ⟨59, true, (143083/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (143083/1000000)⟩, ⟨145, true, (69031/500000)⟩, ⟨248, true, (25117/200000)⟩, ⟨234, true, (15831/125000)⟩, ⟨15, true, (2693/20000)⟩, ⟨189, true, (15701/40000)⟩, ⟨169, true, (15699/50000)⟩, ⟨158, true, (6976/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 76, [76, 73, 75, 7, 56], ⟨589, true, (81977/500000)⟩⟩, ⟨.polynomial 77, [94, 70, 92, 38, 18], ⟨568, true, (158987/1000000)⟩⟩, ⟨.polynomial 90, [74, 5, 81, 90, 24, 89, 48], ⟨136, true, (162909/1000000)⟩⟩, ⟨.polynomial 87, [72, 89, 27, 90, 71, 5, 49], ⟨689, true, (81303/500000)⟩⟩, ⟨.polynomial 91, [46, 38, 14, 91, 84, 52, 44], ⟨268, true, (60017/500000)⟩⟩, ⟨.polynomial 78, [18, 82, 4, 38, 17, 14, 67], ⟨357, true, (2856/15625)⟩⟩, ⟨.polynomial 79, [75, 25, 53, 84, 97, 83, 65], ⟨67, true, (58129/500000)⟩⟩, ⟨.polynomial 24, [50, 84, 79, 18, 81, 85, 67], ⟨467, true, (1451/12500)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (1451/12500)⟩, ⟨67, true, (58129/500000)⟩, ⟨357, true, (2856/15625)⟩, ⟨268, true, (60017/500000)⟩, ⟨689, true, (81303/500000)⟩, ⟨136, true, (162909/1000000)⟩, ⟨568, true, (158987/1000000)⟩, ⟨589, true, (81977/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 25, [82, 16, 78, 19, 50, 85, 68], ⟨478, true, (161277/1000000)⟩⟩, ⟨.polynomial 80, [25, 38, 14, 103, 101, 46, 74], ⟨157, true, (116273/1000000)⟩⟩, ⟨.polynomial 27, [97, 49, 54, 84, 96, 82, 36], ⟨127, true, (218133/1000000)⟩⟩, ⟨.polynomial 81, [79, 56, 94, 82, 55, 81, 68], ⟨267, true, (4753/40000)⟩⟩, ⟨.polynomial 28, [105, 80, 11, 5, 12, 81, 77], ⟨567, true, (22113/200000)⟩⟩, ⟨.polynomial 82, [109, 82, 7, 104, 107, 41, 36], ⟨37, true, (52679/250000)⟩⟩, ⟨.polynomial 83, [102, 82, 57, 97, 101, 53, 35], ⟨126, true, (275533/1000000)⟩⟩, ⟨.polynomial 84, [8, 106, 84], ⟨78, true, (151129/500000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (151129/500000)⟩, ⟨126, true, (275533/1000000)⟩, ⟨37, true, (52679/250000)⟩, ⟨567, true, (22113/200000)⟩, ⟨267, true, (4753/40000)⟩, ⟨127, true, (218133/1000000)⟩, ⟨157, true, (116273/1000000)⟩, ⟨478, true, (161277/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (151129/500000)⟩, ⟨126, true, (275533/1000000)⟩, ⟨37, true, (52679/250000)⟩, ⟨567, true, (22113/200000)⟩, ⟨267, true, (4753/40000)⟩, ⟨127, true, (218133/1000000)⟩, ⟨157, true, (116273/1000000)⟩, ⟨478, true, (161277/1000000)⟩, ⟨467, true, (1451/12500)⟩, ⟨67, true, (58129/500000)⟩, ⟨268, true, (60017/500000)⟩, ⟨689, true, (81303/500000)⟩, ⟨136, true, (162909/1000000)⟩, ⟨568, true, (158987/1000000)⟩, ⟨589, true, (81977/500000)⟩, ⟨59, true, (143083/1000000)⟩, ⟨145, true, (69031/500000)⟩, ⟨248, true, (25117/200000)⟩, ⟨234, true, (15831/125000)⟩, ⟨169, true, (15699/50000)⟩, ⟨378, true, (9857/31250)⟩, ⟨259, true, (12043/40000)⟩, ⟨245, true, (41173/125000)⟩, ⟨239, true, (74939/200000)⟩, ⟨18, true, (375891/1000000)⟩, ⟨78, false, (136323/250000)⟩, ⟨45, true, (16807/50000)⟩, ⟨247, true, (32791/100000)⟩, ⟨789, true, (34309/200000)⟩, ⟨457, true, (7507/50000)⟩, ⟨146, false, (461697/1000000)⟩, ⟨269, false, (231849/500000)⟩, ⟨578, true, (238203/1000000)⟩, ⟨79, true, (24511/200000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 28, 30, 31, 32, 33, 34, 36, 40, 41, 43, 48, 53, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 88, [9, 33, 47], ⟨69, true, (331813/1000000)⟩⟩, ⟨.polynomial 35, [71, 45, 12], ⟨69, false, (620889/1000000)⟩⟩, ⟨.polynomial 39, [45, 7, 55], ⟨247, false, (282681/500000)⟩⟩, ⟨.polynomial 92, [4, 13, 53], ⟨128, true, (488567/1000000)⟩⟩, ⟨.polynomial 43, [8, 66, 51], ⟨269, true, (12193/40000)⟩⟩, ⟨.polynomial 45, [58, 13, 56], ⟨146, true, (944/3125)⟩⟩, ⟨.polynomial 46, [59, 13, 55], ⟨148, true, (347277/1000000)⟩⟩, ⟨.polynomial 49, [26, 38], ⟨129, true, (171661/1000000)⟩⟩]
def state44 : List Endpoint := [⟨129, true, (171661/1000000)⟩, ⟨148, true, (347277/1000000)⟩, ⟨146, true, (944/3125)⟩, ⟨269, true, (12193/40000)⟩, ⟨128, true, (488567/1000000)⟩, ⟨247, false, (282681/500000)⟩, ⟨69, false, (620889/1000000)⟩, ⟨69, true, (331813/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [27, 38], ⟨149, true, (6891/40000)⟩⟩, ⟨.polynomial 52, [25], ⟨134, false, (430969/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [44, 13, 19, 83, 81, 62, 29], ⟨179, true, (127999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [56, 43, 11, 84, 26, 80], ⟨79, true, (61489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [57, 44, 12, 85, 58, 52], ⟨378, false, (431621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [58, 45, 13, 86, 58], ⟨578, false, (481237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 61, 2, 23, 86, 27, 28], ⟨578, true, (120027/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [40, 63, 85, 24, 41, 44, 70], ⟨456, true, (144213/1000000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (144213/1000000)⟩, ⟨578, true, (120027/500000)⟩, ⟨578, false, (481237/1000000)⟩, ⟨378, false, (431621/1000000)⟩, ⟨79, true, (61489/500000)⟩, ⟨179, true, (127999/1000000)⟩, ⟨134, false, (430969/500000)⟩, ⟨149, true, (6891/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [41, 64, 86, 25, 88, 1], ⟨568, true, (159303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 28, 16, 87, 94, 85, 40], ⟨236, true, (122889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 46, 6, 18, 95, 86, 41], ⟨237, true, (95071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [62, 13, 20, 85, 61, 11], ⟨269, false, (463201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 14, 21, 86, 38, 80], ⟨346, true, (23457/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [64, 15, 22, 87, 86, 12], ⟨469, true, (257463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 75, 27, 49, 43, 76, 74], ⟨579, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 31, 27, 89, 91, 82, 43], ⟨368, true, (129587/1000000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (129587/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨469, true, (257463/1000000)⟩, ⟨346, true, (23457/200000)⟩, ⟨269, false, (463201/1000000)⟩, ⟨237, true, (95071/500000)⟩, ⟨236, true, (122889/1000000)⟩, ⟨568, true, (159303/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [66, 2, 19, 90, 67, 15], ⟨146, false, (46039/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [67, 3, 20, 91, 67], ⟨469, false, (47867/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 73, 88, 30, 48, 10, 80], ⟨457, true, (75371/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 74, 89, 31, 88, 38], ⟨789, true, (85993/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 39, 23, 38, 104, 52, 99], ⟨16, true, (191383/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 77, 5, 87, 69, 15], ⟨568, false, (373837/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 81, 38, 83, 90, 42], ⟨137, true, (173097/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [6, 82, 39, 84, 68, 5], ⟨479, false, (94571/250000)⟩⟩]
def state47 : List Endpoint := [⟨479, false, (94571/250000)⟩, ⟨137, true, (173097/1000000)⟩, ⟨568, false, (373837/1000000)⟩, ⟨16, true, (191383/1000000)⟩, ⟨789, true, (85993/500000)⟩, ⟨457, true, (75371/500000)⟩, ⟨469, false, (47867/100000)⟩, ⟨146, false, (46039/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 53, [34, 20, 88], ⟨39, true, (213347/500000)⟩⟩, ⟨.polynomial 54, [107, 106, 6], ⟨45, true, (168371/500000)⟩⟩, ⟨.polynomial 0, [79, 107, 19], ⟨78, false, (543441/1000000)⟩⟩, ⟨.polynomial 55, [6, 105, 85], ⟨18, true, (377383/1000000)⟩⟩, ⟨.polynomial 57, [17, 98, 92], ⟨239, true, (188071/500000)⟩⟩, ⟨.polynomial 58, [103, 101, 21], ⟨245, true, (330213/1000000)⟩⟩, ⟨.polynomial 59, [102, 48, 21], ⟨258, true, (372337/1000000)⟩⟩, ⟨.polynomial 60, [102, 101, 16], ⟨259, true, (301077/1000000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (301077/1000000)⟩, ⟨258, true, (372337/1000000)⟩, ⟨245, true, (330213/1000000)⟩, ⟨239, true, (188071/500000)⟩, ⟨18, true, (377383/1000000)⟩, ⟨78, false, (543441/1000000)⟩, ⟨45, true, (168371/500000)⟩, ⟨39, true, (213347/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨259, true, (301077/1000000)⟩, ⟨258, true, (372337/1000000)⟩, ⟨245, true, (330213/1000000)⟩, ⟨239, true, (188071/500000)⟩, ⟨18, true, (377383/1000000)⟩, ⟨78, false, (543441/1000000)⟩, ⟨45, true, (168371/500000)⟩, ⟨39, true, (213347/500000)⟩, ⟨479, false, (94571/250000)⟩, ⟨137, true, (173097/1000000)⟩, ⟨568, false, (373837/1000000)⟩, ⟨789, true, (85993/500000)⟩, ⟨457, true, (75371/500000)⟩, ⟨469, false, (47867/100000)⟩, ⟨146, false, (46039/100000)⟩, ⟨368, true, (129587/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨469, true, (257463/1000000)⟩, ⟨346, true, (23457/200000)⟩, ⟨269, false, (463201/1000000)⟩, ⟨237, true, (95071/500000)⟩, ⟨236, true, (122889/1000000)⟩, ⟨578, true, (120027/500000)⟩, ⟨79, true, (61489/500000)⟩, ⟨179, true, (127999/1000000)⟩, ⟨134, false, (430969/500000)⟩, ⟨149, true, (6891/40000)⟩, ⟨148, true, (347277/1000000)⟩, ⟨146, true, (944/3125)⟩, ⟨269, true, (12193/40000)⟩, ⟨128, true, (488567/1000000)⟩, ⟨247, false, (282681/500000)⟩, ⟨78, true, (151129/500000)⟩, ⟨126, true, (275533/1000000)⟩, ⟨157, true, (116273/1000000)⟩, ⟨689, true, (81303/500000)⟩, ⟨136, true, (162909/1000000)⟩, ⟨59, true, (143083/1000000)⟩, ⟨248, true, (25117/200000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 46, 51, 52, 55, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 63, [18, 62, 17], ⟨349, true, (116937/250000)⟩⟩, ⟨.polynomial 89, [37, 16, 56], ⟨138, true, (48187/125000)⟩⟩, ⟨.polynomial 65, [65, 17, 55], ⟨378, true, (315587/1000000)⟩⟩, ⟨.polynomial 66, [18, 65, 38], ⟨389, true, (385193/1000000)⟩⟩, ⟨.polynomial 69, [38, 26, 58], ⟨158, true, (449327/1000000)⟩⟩, ⟨.polynomial 70, [61, 29, 57], ⟨169, true, (313999/1000000)⟩⟩, ⟨.polynomial 71, [60, 30, 17], ⟨189, true, (78597/200000)⟩⟩, ⟨.polynomial 72, [83, 82, 44, 11, 56], ⟨15, true, (67621/500000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (67621/500000)⟩, ⟨189, true, (78597/200000)⟩, ⟨169, true, (313999/1000000)⟩, ⟨158, true, (449327/1000000)⟩, ⟨389, true, (385193/1000000)⟩, ⟨378, true, (315587/1000000)⟩, ⟨138, true, (48187/125000)⟩, ⟨349, true, (116937/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 73, [80, 77, 11, 46, 54], ⟨234, true, (12753/100000)⟩⟩, ⟨.polynomial 10, [0, 36, 80, 73, 34], ⟨248, true, (63131/500000)⟩⟩, ⟨.polynomial 86, [12, 36, 81, 69, 57], ⟨145, true, (138539/1000000)⟩⟩, ⟨.polynomial 75, [17, 68, 3, 70, 51], ⟨59, true, (71723/500000)⟩⟩, ⟨.polynomial 76, [72, 69, 71, 7, 52], ⟨589, true, (20603/125000)⟩⟩, ⟨.polynomial 77, [89, 66, 87, 35, 18], ⟨568, true, (79923/500000)⟩⟩, ⟨.polynomial 90, [70, 5, 77, 85, 23, 84, 45], ⟨136, true, (40903/250000)⟩⟩, ⟨.polynomial 87, [68, 84, 26, 85, 67, 5, 46], ⟨689, true, (163221/1000000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (163221/1000000)⟩, ⟨136, true, (40903/250000)⟩, ⟨568, true, (79923/500000)⟩, ⟨589, true, (20603/125000)⟩, ⟨59, true, (71723/500000)⟩, ⟨145, true, (138539/1000000)⟩, ⟨248, true, (63131/500000)⟩, ⟨234, true, (12753/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 91, [43, 37, 14, 86, 80, 49, 41], ⟨268, true, (60417/500000)⟩⟩, ⟨.polynomial 78, [18, 78, 4, 37, 17, 14, 63], ⟨357, true, (183667/1000000)⟩⟩, ⟨.polynomial 79, [71, 25, 50, 80, 92, 79, 61], ⟨67, true, (11663/100000)⟩⟩, ⟨.polynomial 24, [47, 80, 75, 18, 77, 81, 63], ⟨467, true, (58147/500000)⟩⟩, ⟨.polynomial 25, [78, 16, 74, 19, 47, 81, 64], ⟨478, true, (20221/125000)⟩⟩, ⟨.polynomial 80, [25, 37, 14, 98, 96, 43, 70], ⟨157, true, (23343/200000)⟩⟩, ⟨.polynomial 27, [92, 46, 51, 80, 91, 78, 35], ⟨127, true, (13683/62500)⟩⟩, ⟨.polynomial 81, [75, 53, 90, 78, 52, 77, 64], ⟨267, true, (11947/100000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (11947/100000)⟩, ⟨127, true, (13683/62500)⟩, ⟨157, true, (23343/200000)⟩, ⟨478, true, (20221/125000)⟩, ⟨467, true, (58147/500000)⟩, ⟨67, true, (11663/100000)⟩, ⟨357, true, (183667/1000000)⟩, ⟨268, true, (60417/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 28, [100, 76, 11, 5, 12, 77, 73], ⟨567, true, (110789/1000000)⟩⟩, ⟨.polynomial 82, [104, 78, 7, 99, 102, 40, 35], ⟨37, true, (42253/200000)⟩⟩, ⟨.polynomial 83, [97, 78, 54, 93, 96, 50, 34], ⟨126, true, (276351/1000000)⟩⟩, ⟨.polynomial 84, [8, 101, 80], ⟨78, true, (30263/100000)⟩⟩, ⟨.polynomial 88, [9, 51, 80], ⟨69, true, (5197/15625)⟩⟩, ⟨.polynomial 35, [103, 78, 13], ⟨69, false, (310137/500000)⟩⟩, ⟨.polynomial 39, [78, 7, 88], ⟨247, false, (564567/1000000)⟩⟩, ⟨.polynomial 92, [4, 14, 86], ⟨128, true, (98037/200000)⟩⟩]
def state52 : List Endpoint := [⟨128, true, (98037/200000)⟩, ⟨247, false, (564567/1000000)⟩, ⟨69, false, (310137/500000)⟩, ⟨69, true, (5197/15625)⟩, ⟨78, true, (30263/100000)⟩, ⟨126, true, (276351/1000000)⟩, ⟨37, true, (42253/200000)⟩, ⟨567, true, (110789/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨128, true, (98037/200000)⟩, ⟨247, false, (564567/1000000)⟩, ⟨69, false, (310137/500000)⟩, ⟨69, true, (5197/15625)⟩, ⟨78, true, (30263/100000)⟩, ⟨126, true, (276351/1000000)⟩, ⟨37, true, (42253/200000)⟩, ⟨567, true, (110789/1000000)⟩, ⟨267, true, (11947/100000)⟩, ⟨157, true, (23343/200000)⟩, ⟨478, true, (20221/125000)⟩, ⟨467, true, (58147/500000)⟩, ⟨67, true, (11663/100000)⟩, ⟨268, true, (60417/500000)⟩, ⟨689, true, (163221/1000000)⟩, ⟨136, true, (40903/250000)⟩, ⟨568, true, (79923/500000)⟩, ⟨589, true, (20603/125000)⟩, ⟨59, true, (71723/500000)⟩, ⟨145, true, (138539/1000000)⟩, ⟨248, true, (63131/500000)⟩, ⟨234, true, (12753/100000)⟩, ⟨169, true, (313999/1000000)⟩, ⟨378, true, (315587/1000000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨245, true, (330213/1000000)⟩, ⟨239, true, (188071/500000)⟩, ⟨18, true, (377383/1000000)⟩, ⟨78, false, (543441/1000000)⟩, ⟨45, true, (168371/500000)⟩, ⟨789, true, (85993/500000)⟩, ⟨457, true, (75371/500000)⟩, ⟨146, false, (46039/100000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨269, false, (463201/1000000)⟩, ⟨578, true, (120027/500000)⟩, ⟨56, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 32, 34, 35, 36, 37, 38, 43, 44, 46, 48, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 43, [8, 64, 49], ⟨269, true, (30547/100000)⟩⟩, ⟨.polynomial 45, [56, 12, 54], ⟨146, true, (151147/500000)⟩⟩, ⟨.polynomial 46, [57, 12, 53], ⟨148, true, (43471/125000)⟩⟩, ⟨.polynomial 49, [25, 37], ⟨129, true, (10739/62500)⟩⟩, ⟨.polynomial 51, [26, 36], ⟨149, true, (172687/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨134, false, (861461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [42, 13, 18, 80, 78, 60, 28], ⟨179, true, (64001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [54, 42, 11, 81, 25, 77], ⟨79, true, (30791/250000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (30791/250000)⟩, ⟨179, true, (64001/500000)⟩, ⟨134, false, (861461/1000000)⟩, ⟨149, true, (172687/1000000)⟩, ⟨129, true, (10739/62500)⟩, ⟨148, true, (43471/125000)⟩, ⟨146, true, (151147/500000)⟩, ⟨269, true, (30547/100000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [55, 43, 12, 82, 56, 50], ⟨378, false, (53951/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [56, 44, 13, 83, 56], ⟨578, false, (96173/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 59, 2, 22, 83, 26, 27], ⟨578, true, (240869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 61, 82, 23, 40, 42, 68], ⟨456, true, (144593/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [40, 62, 83, 24, 85, 1], ⟨568, true, (31997/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 27, 16, 84, 91, 82, 39], ⟨236, true, (61521/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 44, 6, 18, 92, 83, 40], ⟨237, true, (190761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [60, 13, 20, 82, 59, 11], ⟨269, false, (462969/1000000)⟩⟩]
def state54 : List Endpoint := [⟨269, false, (462969/1000000)⟩, ⟨237, true, (190761/1000000)⟩, ⟨236, true, (61521/500000)⟩, ⟨568, true, (31997/200000)⟩, ⟨456, true, (144593/1000000)⟩, ⟨578, true, (240869/1000000)⟩, ⟨578, false, (96173/200000)⟩, ⟨378, false, (53951/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 14, 21, 83, 37, 78], ⟨346, true, (5881/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [62, 15, 22, 84, 83, 12], ⟨469, true, (64419/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 29, 26, 85, 87, 79, 41], ⟨368, true, (64833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 1, 18, 86, 64, 14], ⟨146, false, (229851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [64, 2, 19, 87, 64], ⟨469, false, (19121/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [5, 70, 85, 29, 46, 9, 77], ⟨457, true, (75507/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 71, 86, 30, 85, 36], ⟨789, true, (43049/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 37, 22, 36, 100, 50, 95], ⟨16, true, (192111/1000000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (192111/1000000)⟩, ⟨789, true, (43049/250000)⟩, ⟨457, true, (75507/500000)⟩, ⟨469, false, (19121/40000)⟩, ⟨146, false, (229851/500000)⟩, ⟨368, true, (64833/500000)⟩, ⟨469, true, (64419/250000)⟩, ⟨346, true, (5881/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 74, 5, 84, 66, 14], ⟨568, false, (186811/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 78, 36, 80, 87, 40], ⟨137, true, (173499/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [6, 79, 37, 81, 65, 5], ⟨479, false, (23611/62500)⟩⟩, ⟨.polynomial 53, [33, 19, 85], ⟨39, true, (427429/1000000)⟩⟩, ⟨.polynomial 54, [103, 102, 6], ⟨45, true, (168507/500000)⟩⟩, ⟨.polynomial 0, [76, 103, 18], ⟨78, false, (271313/500000)⟩⟩, ⟨.polynomial 55, [6, 101, 82], ⟨18, true, (378111/1000000)⟩⟩, ⟨.polynomial 57, [16, 95, 89], ⟨239, true, (376761/1000000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (376761/1000000)⟩, ⟨18, true, (378111/1000000)⟩, ⟨78, false, (271313/500000)⟩, ⟨45, true, (168507/500000)⟩, ⟨39, true, (427429/1000000)⟩, ⟨479, false, (23611/62500)⟩, ⟨137, true, (173499/1000000)⟩, ⟨568, false, (186811/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [99, 97, 20], ⟨245, true, (330593/1000000)⟩⟩, ⟨.polynomial 59, [98, 46, 20], ⟨258, true, (373819/1000000)⟩⟩, ⟨.polynomial 63, [17, 93, 16], ⟨349, true, (58537/125000)⟩⟩, ⟨.polynomial 89, [50, 16, 87], ⟨138, true, (193139/500000)⟩⟩, ⟨.polynomial 65, [96, 17, 86], ⟨378, true, (157833/500000)⟩⟩, ⟨.polynomial 66, [18, 96, 51], ⟨389, true, (385887/1000000)⟩⟩, ⟨.polynomial 69, [47, 27, 89], ⟨158, true, (56323/125000)⟩⟩, ⟨.polynomial 70, [92, 32, 88], ⟨169, true, (157001/500000)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (157001/500000)⟩, ⟨158, true, (56323/125000)⟩, ⟨389, true, (385887/1000000)⟩, ⟨378, true, (157833/500000)⟩, ⟨138, true, (193139/500000)⟩, ⟨349, true, (58537/125000)⟩, ⟨258, true, (373819/1000000)⟩, ⟨245, true, (330593/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨169, true, (157001/500000)⟩, ⟨158, true, (56323/125000)⟩, ⟨389, true, (385887/1000000)⟩, ⟨378, true, (157833/500000)⟩, ⟨138, true, (193139/500000)⟩, ⟨349, true, (58537/125000)⟩, ⟨258, true, (373819/1000000)⟩, ⟨245, true, (330593/1000000)⟩, ⟨239, true, (376761/1000000)⟩, ⟨18, true, (378111/1000000)⟩, ⟨78, false, (271313/500000)⟩, ⟨45, true, (168507/500000)⟩, ⟨39, true, (427429/1000000)⟩, ⟨479, false, (23611/62500)⟩, ⟨137, true, (173499/1000000)⟩, ⟨568, false, (186811/500000)⟩, ⟨789, true, (43049/250000)⟩, ⟨457, true, (75507/500000)⟩, ⟨469, false, (19121/40000)⟩, ⟨146, false, (229851/500000)⟩, ⟨368, true, (64833/500000)⟩, ⟨269, false, (462969/1000000)⟩, ⟨237, true, (190761/1000000)⟩, ⟨236, true, (61521/500000)⟩, ⟨578, true, (240869/1000000)⟩, ⟨79, true, (30791/250000)⟩, ⟨179, true, (64001/500000)⟩, ⟨134, false, (861461/1000000)⟩, ⟨149, true, (172687/1000000)⟩, ⟨148, true, (43471/125000)⟩, ⟨146, true, (151147/500000)⟩, ⟨269, true, (30547/100000)⟩, ⟨128, true, (98037/200000)⟩, ⟨247, false, (564567/1000000)⟩, ⟨78, true, (30263/100000)⟩, ⟨126, true, (276351/1000000)⟩, ⟨59, true, (71723/500000)⟩, ⟨248, true, (63131/500000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 44, 45, 58, 60, 64, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 71, [54, 26, 16], ⟨189, true, (196599/500000)⟩⟩, ⟨.polynomial 72, [77, 76, 37, 10, 50], ⟨15, true, (135517/1000000)⟩⟩, ⟨.polynomial 73, [74, 71, 10, 39, 48], ⟨234, true, (12791/100000)⟩⟩, ⟨.polynomial 10, [0, 32, 74, 67, 30], ⟨248, true, (63279/500000)⟩⟩, ⟨.polynomial 86, [11, 32, 75, 63, 51], ⟨145, true, (13877/100000)⟩⟩, ⟨.polynomial 75, [16, 62, 3, 64, 45], ⟨59, true, (35903/250000)⟩⟩, ⟨.polynomial 76, [66, 63, 65, 7, 46], ⟨589, true, (82603/500000)⟩⟩, ⟨.polynomial 77, [83, 60, 81, 31, 17], ⟨568, true, (80113/500000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (80113/500000)⟩, ⟨589, true, (82603/500000)⟩, ⟨59, true, (35903/250000)⟩, ⟨145, true, (13877/100000)⟩, ⟨248, true, (63279/500000)⟩, ⟨234, true, (12791/100000)⟩, ⟨15, true, (135517/1000000)⟩, ⟨189, true, (196599/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 90, [64, 5, 71, 79, 22, 78, 41], ⟨136, true, (163971/1000000)⟩⟩, ⟨.polynomial 87, [62, 78, 25, 79, 61, 5, 42], ⟨689, true, (81767/500000)⟩⟩, ⟨.polynomial 91, [39, 33, 14, 80, 74, 45, 37], ⟨268, true, (60603/500000)⟩⟩, ⟨.polynomial 78, [17, 72, 4, 33, 49, 14, 57], ⟨357, true, (184051/1000000)⟩⟩, ⟨.polynomial 79, [65, 24, 46, 74, 86, 73, 55], ⟨67, true, (116787/1000000)⟩⟩, ⟨.polynomial 24, [43, 74, 69, 18, 71, 75, 57], ⟨467, true, (29099/250000)⟩⟩, ⟨.polynomial 25, [72, 16, 68, 19, 43, 75, 58], ⟨478, true, (81001/500000)⟩⟩, ⟨.polynomial 80, [24, 54, 14, 92, 90, 39, 64], ⟨157, true, (2923/25000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (2923/25000)⟩, ⟨478, true, (81001/500000)⟩, ⟨467, true, (29099/250000)⟩, ⟨67, true, (116787/1000000)⟩, ⟨357, true, (184051/1000000)⟩, ⟨268, true, (60603/500000)⟩, ⟨689, true, (81767/500000)⟩, ⟨136, true, (163971/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [86, 42, 47, 74, 85, 72, 34], ⟨127, true, (4387/20000)⟩⟩, ⟨.polynomial 81, [69, 49, 84, 72, 48, 71, 58], ⟨267, true, (4791/40000)⟩⟩, ⟨.polynomial 82, [97, 71, 6, 92, 95, 38, 33], ⟨37, true, (105751/500000)⟩⟩, ⟨.polynomial 83, [90, 71, 49, 86, 89, 45, 32], ⟨126, true, (34597/125000)⟩⟩, ⟨.polynomial 84, [7, 94, 73], ⟨78, true, (302787/1000000)⟩⟩, ⟨.polynomial 88, [8, 46, 73], ⟨69, true, (332951/1000000)⟩⟩, ⟨.polynomial 35, [96, 71, 12], ⟨69, false, (619961/1000000)⟩⟩, ⟨.polynomial 39, [71, 6, 81], ⟨247, false, (112829/200000)⟩⟩]
def state60 : List Endpoint := [⟨247, false, (112829/200000)⟩, ⟨69, false, (619961/1000000)⟩, ⟨69, true, (332951/1000000)⟩, ⟨78, true, (302787/1000000)⟩, ⟨126, true, (34597/125000)⟩, ⟨37, true, (105751/500000)⟩, ⟨267, true, (4791/40000)⟩, ⟨127, true, (4387/20000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 92, [4, 13, 79], ⟨128, true, (245491/500000)⟩⟩, ⟨.polynomial 43, [7, 92, 77], ⟨269, true, (12231/40000)⟩⟩, ⟨.polynomial 45, [84, 12, 82], ⟨146, true, (75599/250000)⟩⟩, ⟨.polynomial 46, [85, 12, 81], ⟨148, true, (174001/500000)⟩⟩, ⟨.polynomial 49, [28, 49], ⟨129, true, (171897/1000000)⟩⟩, ⟨.polynomial 51, [29, 48], ⟨149, true, (172899/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨134, false, (86123/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [81, 55, 10, 108, 25, 104], ⟨79, true, (123247/1000000)⟩⟩]
def state61 : List Endpoint := [⟨79, true, (123247/1000000)⟩, ⟨134, false, (86123/100000)⟩, ⟨149, true, (172899/1000000)⟩, ⟨129, true, (171897/1000000)⟩, ⟨148, true, (174001/500000)⟩, ⟨146, true, (75599/250000)⟩, ⟨269, true, (12231/40000)⟩, ⟨128, true, (245491/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨79, true, (123247/1000000)⟩, ⟨134, false, (86123/100000)⟩, ⟨149, true, (172899/1000000)⟩, ⟨129, true, (171897/1000000)⟩, ⟨148, true, (174001/500000)⟩, ⟨146, true, (75599/250000)⟩, ⟨269, true, (12231/40000)⟩, ⟨128, true, (245491/500000)⟩, ⟨247, false, (112829/200000)⟩, ⟨69, false, (619961/1000000)⟩, ⟨69, true, (332951/1000000)⟩, ⟨78, true, (302787/1000000)⟩, ⟨126, true, (34597/125000)⟩, ⟨37, true, (105751/500000)⟩, ⟨267, true, (4791/40000)⟩, ⟨157, true, (2923/25000)⟩, ⟨467, true, (29099/250000)⟩, ⟨67, true, (116787/1000000)⟩, ⟨268, true, (60603/500000)⟩, ⟨689, true, (81767/500000)⟩, ⟨136, true, (163971/1000000)⟩, ⟨568, true, (80113/500000)⟩, ⟨589, true, (82603/500000)⟩, ⟨59, true, (35903/250000)⟩, ⟨248, true, (63279/500000)⟩, ⟨234, true, (12791/100000)⟩, ⟨169, true, (157001/500000)⟩, ⟨378, true, (157833/500000)⟩, ⟨245, true, (330593/1000000)⟩, ⟨239, true, (376761/1000000)⟩, ⟨18, true, (378111/1000000)⟩, ⟨78, false, (271313/500000)⟩, ⟨45, true, (168507/500000)⟩, ⟨789, true, (43049/250000)⟩, ⟨457, true, (75507/500000)⟩, ⟨578, true, (240869/1000000)⟩, ⟨179, true, (64001/500000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 32, 35, 39, 40, 41, 42, 43, 48, 49, 56, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [49, 35, 11, 76, 50, 44], ⟨378, false, (215801/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [50, 36, 12, 77, 50], ⟨578, false, (120177/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 53, 2, 19, 77, 23, 24], ⟨578, true, (48247/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [34, 55, 76, 20, 35, 37, 62], ⟨456, true, (36191/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [35, 56, 77, 21, 79, 1], ⟨568, true, (5009/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 24, 15, 78, 85, 76, 34], ⟨236, true, (30777/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 39, 6, 17, 86, 77, 35], ⟨237, true, (7641/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 12, 19, 76, 53, 10], ⟨269, false, (462859/1000000)⟩⟩]
def state62 : List Endpoint := [⟨269, false, (462859/1000000)⟩, ⟨237, true, (7641/40000)⟩, ⟨236, true, (30777/250000)⟩, ⟨568, true, (5009/31250)⟩, ⟨456, true, (36191/250000)⟩, ⟨578, true, (48247/200000)⟩, ⟨578, false, (120177/250000)⟩, ⟨378, false, (215801/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 13, 20, 77, 33, 72], ⟨346, true, (58883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [56, 14, 21, 78, 77, 11], ⟨469, true, (257779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 26, 24, 79, 81, 73, 37], ⟨368, true, (64853/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 1, 17, 80, 58, 13], ⟨146, false, (229687/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [58, 2, 18, 81, 58], ⟨469, false, (11943/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [5, 64, 79, 27, 41, 9, 71], ⟨457, true, (151139/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 65, 80, 28, 79, 33], ⟨789, true, (1723/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [60, 34, 21, 33, 94, 45, 89], ⟨16, true, (12029/62500)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (12029/62500)⟩, ⟨789, true, (1723/10000)⟩, ⟨457, true, (151139/1000000)⟩, ⟨469, false, (11943/25000)⟩, ⟨146, false, (229687/500000)⟩, ⟨368, true, (64853/500000)⟩, ⟨469, true, (257779/1000000)⟩, ⟨346, true, (58883/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 68, 5, 78, 60, 14], ⟨568, false, (373531/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 72, 33, 74, 81, 37], ⟨137, true, (34739/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [6, 73, 34, 75, 59, 5], ⟨479, false, (75507/200000)⟩⟩, ⟨.polynomial 53, [32, 19, 79], ⟨39, true, (427749/1000000)⟩⟩, ⟨.polynomial 54, [97, 96, 6], ⟨45, true, (337139/1000000)⟩⟩, ⟨.polynomial 0, [70, 97, 18], ⟨78, false, (27113/50000)⟩⟩, ⟨.polynomial 55, [6, 95, 76], ⟨18, true, (11827/31250)⟩⟩, ⟨.polynomial 57, [16, 89, 83], ⟨239, true, (15081/40000)⟩⟩]
def state64 : List Endpoint := [⟨239, true, (15081/40000)⟩, ⟨18, true, (11827/31250)⟩, ⟨78, false, (27113/50000)⟩, ⟨45, true, (337139/1000000)⟩, ⟨39, true, (427749/1000000)⟩, ⟨479, false, (75507/200000)⟩, ⟨137, true, (34739/200000)⟩, ⟨568, false, (373531/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [93, 91, 20], ⟨245, true, (82691/250000)⟩⟩, ⟨.polynomial 59, [92, 43, 20], ⟨258, true, (187247/500000)⟩⟩, ⟨.polynomial 63, [17, 87, 16], ⟨349, true, (93709/200000)⟩⟩, ⟨.polynomial 89, [47, 16, 81], ⟨138, true, (386677/1000000)⟩⟩, ⟨.polynomial 65, [90, 17, 80], ⟨378, true, (157853/500000)⟩⟩, ⟨.polynomial 66, [18, 90, 48], ⟨389, true, (1207/3125)⟩⟩, ⟨.polynomial 69, [45, 27, 83], ⟨158, true, (90231/200000)⟩⟩, ⟨.polynomial 71, [84, 67, 16], ⟨189, true, (196651/500000)⟩⟩]
def state65 : List Endpoint := [⟨189, true, (196651/500000)⟩, ⟨158, true, (90231/200000)⟩, ⟨389, true, (1207/3125)⟩, ⟨378, true, (157853/500000)⟩, ⟨138, true, (386677/1000000)⟩, ⟨349, true, (93709/200000)⟩, ⟨258, true, (187247/500000)⟩, ⟨245, true, (82691/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 72, [107, 106, 55, 9, 80], ⟨15, true, (135647/1000000)⟩⟩, ⟨.polynomial 73, [104, 101, 9, 57, 78], ⟨234, true, (5123/40000)⟩⟩, ⟨.polynomial 10, [0, 38, 104, 97, 35], ⟨248, true, (126693/1000000)⟩⟩, ⟨.polynomial 86, [10, 37, 105, 93, 81], ⟨145, true, (138883/1000000)⟩⟩, ⟨.polynomial 75, [15, 92, 3, 94, 75], ⟨59, true, (143689/1000000)⟩⟩, ⟨.polynomial 76, [96, 93, 95, 6, 76], ⟨589, true, (8269/50000)⟩⟩, ⟨.polynomial 77, [113, 90, 111, 35, 16], ⟨568, true, (40099/250000)⟩⟩, ⟨.polynomial 90, [94, 5, 101, 109, 21, 108, 47], ⟨136, true, (164153/1000000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (164153/1000000)⟩, ⟨568, true, (40099/250000)⟩, ⟨589, true, (8269/50000)⟩, ⟨59, true, (143689/1000000)⟩, ⟨145, true, (138883/1000000)⟩, ⟨248, true, (126693/1000000)⟩, ⟨234, true, (5123/40000)⟩, ⟨15, true, (135647/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨136, true, (164153/1000000)⟩, ⟨568, true, (40099/250000)⟩, ⟨589, true, (8269/50000)⟩, ⟨59, true, (143689/1000000)⟩, ⟨145, true, (138883/1000000)⟩, ⟨248, true, (126693/1000000)⟩, ⟨234, true, (5123/40000)⟩, ⟨189, true, (196651/500000)⟩, ⟨389, true, (1207/3125)⟩, ⟨378, true, (157853/500000)⟩, ⟨138, true, (386677/1000000)⟩, ⟨349, true, (93709/200000)⟩, ⟨258, true, (187247/500000)⟩, ⟨245, true, (82691/250000)⟩, ⟨239, true, (15081/40000)⟩, ⟨18, true, (11827/31250)⟩, ⟨78, false, (27113/50000)⟩, ⟨45, true, (337139/1000000)⟩, ⟨39, true, (427749/1000000)⟩, ⟨479, false, (75507/200000)⟩, ⟨568, false, (373531/1000000)⟩, ⟨789, true, (1723/10000)⟩, ⟨457, true, (151139/1000000)⟩, ⟨469, false, (11943/25000)⟩, ⟨146, false, (229687/500000)⟩, ⟨368, true, (64853/500000)⟩, ⟨269, false, (462859/1000000)⟩, ⟨237, true, (7641/40000)⟩, ⟨236, true, (30777/250000)⟩, ⟨578, true, (48247/200000)⟩, ⟨79, true, (123247/1000000)⟩, ⟨134, false, (86123/100000)⟩, ⟨148, true, (174001/500000)⟩, ⟨146, true, (75599/250000)⟩, ⟨269, true, (12231/40000)⟩, ⟨128, true, (245491/500000)⟩, ⟨247, false, (112829/200000)⟩, ⟨78, true, (302787/1000000)⟩, ⟨126, true, (34597/125000)⟩, ⟨169, true, (157001/500000)⟩, ⟨179, true, (64001/500000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 32, 33, 34, 37, 40, 41, 44, 45, 46, 47, 48, 51, 52, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [56, 72, 21, 73, 55, 5, 36], ⟨689, true, (10231/62500)⟩⟩, ⟨.polynomial 91, [33, 29, 11, 74, 68, 39, 32], ⟨268, true, (121387/1000000)⟩⟩, ⟨.polynomial 78, [14, 66, 4, 29, 43, 11, 51], ⟨357, true, (5757/31250)⟩⟩, ⟨.polynomial 79, [59, 21, 40, 68, 80, 67, 49], ⟨67, true, (23371/200000)⟩⟩, ⟨.polynomial 24, [37, 68, 63, 15, 65, 69, 51], ⟨467, true, (29111/250000)⟩⟩, ⟨.polynomial 25, [66, 13, 62, 16, 37, 69, 52], ⟨478, true, (81057/500000)⟩⟩, ⟨.polynomial 80, [21, 48, 13, 86, 84, 35, 58], ⟨157, true, (14627/125000)⟩⟩, ⟨.polynomial 27, [80, 47, 41, 68, 79, 66, 30], ⟨127, true, (219549/1000000)⟩⟩]
def state67 : List Endpoint := [⟨127, true, (219549/1000000)⟩, ⟨157, true, (14627/125000)⟩, ⟨478, true, (81057/500000)⟩, ⟨467, true, (29111/250000)⟩, ⟨67, true, (23371/200000)⟩, ⟨357, true, (5757/31250)⟩, ⟨268, true, (121387/1000000)⟩, ⟨689, true, (10231/62500)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 81, [63, 43, 78, 66, 42, 65, 52], ⟨267, true, (119923/1000000)⟩⟩, ⟨.polynomial 82, [91, 65, 6, 86, 89, 34, 29], ⟨37, true, (105803/500000)⟩⟩, ⟨.polynomial 83, [84, 65, 43, 80, 83, 50, 29], ⟨126, true, (138489/500000)⟩⟩, ⟨.polynomial 84, [7, 88, 67], ⟨78, true, (60571/200000)⟩⟩, ⟨.polynomial 88, [8, 42, 67], ⟨69, true, (166551/500000)⟩⟩, ⟨.polynomial 35, [90, 65, 12], ⟨69, false, (619799/1000000)⟩⟩, ⟨.polynomial 39, [65, 6, 75], ⟨247, false, (281973/500000)⟩⟩, ⟨.polynomial 92, [4, 13, 73], ⟨128, true, (98273/200000)⟩⟩]
def state68 : List Endpoint := [⟨128, true, (98273/200000)⟩, ⟨247, false, (281973/500000)⟩, ⟨69, false, (619799/1000000)⟩, ⟨69, true, (166551/500000)⟩, ⟨78, true, (60571/200000)⟩, ⟨126, true, (138489/500000)⟩, ⟨37, true, (105803/500000)⟩, ⟨267, true, (119923/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 43, [7, 86, 71], ⟨269, true, (305923/1000000)⟩⟩, ⟨.polynomial 45, [78, 12, 76], ⟨146, true, (75611/250000)⟩⟩, ⟨.polynomial 46, [79, 12, 75], ⟨148, true, (174057/500000)⟩⟩, ⟨.polynomial 49, [58, 45], ⟨129, true, (17193/100000)⟩⟩, ⟨.polynomial 51, [59, 44], ⟨149, true, (173/1000)⟩⟩, ⟨.polynomial 52, [25], ⟨134, false, (861117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [75, 51, 10, 102, 25, 98], ⟨79, true, (24657/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [76, 52, 11, 103, 77, 71], ⟨378, false, (1079/2500)⟩⟩]
def state69 : List Endpoint := [⟨378, false, (1079/2500)⟩, ⟨79, true, (24657/200000)⟩, ⟨134, false, (861117/1000000)⟩, ⟨149, true, (173/1000)⟩, ⟨129, true, (17193/100000)⟩, ⟨148, true, (174057/500000)⟩, ⟨146, true, (75611/250000)⟩, ⟨269, true, (305923/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [77, 53, 12, 104, 77], ⟨578, false, (1502/3125)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 80, 2, 21, 104, 26, 27], ⟨578, true, (120701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [42, 82, 103, 22, 43, 48, 89], ⟨456, true, (72421/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [43, 83, 104, 23, 106, 1], ⟨568, true, (6417/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 27, 15, 105, 112, 103, 42], ⟨236, true, (1924/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [81, 50, 6, 17, 113, 104, 43], ⟨237, true, (191139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [81, 12, 19, 103, 80, 10], ⟨269, false, (57851/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [82, 13, 20, 104, 37, 99], ⟨346, true, (11783/100000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (11783/100000)⟩, ⟨269, false, (57851/125000)⟩, ⟨237, true, (191139/1000000)⟩, ⟨236, true, (1924/15625)⟩, ⟨568, true, (6417/40000)⟩, ⟨456, true, (72421/500000)⟩, ⟨578, true, (120701/500000)⟩, ⟨578, false, (1502/3125)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨346, true, (11783/100000)⟩, ⟨269, false, (57851/125000)⟩, ⟨237, true, (191139/1000000)⟩, ⟨236, true, (1924/15625)⟩, ⟨568, true, (6417/40000)⟩, ⟨456, true, (72421/500000)⟩, ⟨578, true, (120701/500000)⟩, ⟨578, false, (1502/3125)⟩, ⟨378, false, (1079/2500)⟩, ⟨79, true, (24657/200000)⟩, ⟨134, false, (861117/1000000)⟩, ⟨149, true, (173/1000)⟩, ⟨148, true, (174057/500000)⟩, ⟨146, true, (75611/250000)⟩, ⟨269, true, (305923/1000000)⟩, ⟨128, true, (98273/200000)⟩, ⟨247, false, (281973/500000)⟩, ⟨78, true, (60571/200000)⟩, ⟨126, true, (138489/500000)⟩, ⟨37, true, (105803/500000)⟩, ⟨267, true, (119923/1000000)⟩, ⟨157, true, (14627/125000)⟩, ⟨467, true, (29111/250000)⟩, ⟨268, true, (121387/1000000)⟩, ⟨689, true, (10231/62500)⟩, ⟨136, true, (164153/1000000)⟩, ⟨59, true, (143689/1000000)⟩, ⟨248, true, (126693/1000000)⟩, ⟨378, true, (157853/500000)⟩, ⟨245, true, (82691/250000)⟩, ⟨18, true, (11827/31250)⟩, ⟨169, true, (157001/500000)⟩, ⟨179, true, (64001/500000)⟩, ⟨259, true, (301077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 27, 30, 31, 32, 35, 37, 41, 45, 47, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [42, 13, 18, 63, 62, 11], ⟨469, true, (64457/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [17, 23, 21, 64, 66, 58, 29], ⟨368, true, (64863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [43, 1, 16, 65, 44, 13], ⟨146, false, (91843/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [44, 2, 17, 66, 44], ⟨469, false, (119393/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [5, 49, 64, 24, 33, 9, 56], ⟨457, true, (30239/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 50, 65, 25, 64, 29], ⟨789, true, (172351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 30, 20, 29, 79, 36, 74], ⟨16, true, (38527/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 53, 5, 63, 46, 14], ⟨568, false, (93373/250000)⟩⟩]
def state71 : List Endpoint := [⟨568, false, (93373/250000)⟩, ⟨16, true, (38527/200000)⟩, ⟨789, true, (172351/1000000)⟩, ⟨457, true, (30239/200000)⟩, ⟨469, false, (119393/250000)⟩, ⟨146, false, (91843/200000)⟩, ⟨368, true, (64863/500000)⟩, ⟨469, true, (64457/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 57, 30, 59, 66, 33], ⟨137, true, (5431/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [6, 58, 31, 60, 45, 5], ⟨479, false, (188709/500000)⟩⟩, ⟨.polynomial 53, [29, 19, 64], ⟨39, true, (427891/1000000)⟩⟩, ⟨.polynomial 54, [82, 81, 6], ⟨45, true, (67439/200000)⟩⟩, ⟨.polynomial 55, [5, 79, 60], ⟨18, true, (75727/200000)⟩⟩, ⟨.polynomial 57, [15, 73, 67], ⟨239, true, (377139/1000000)⟩⟩, ⟨.polynomial 58, [77, 75, 19], ⟨245, true, (165421/500000)⟩⟩, ⟨.polynomial 59, [76, 38, 19], ⟨258, true, (93703/250000)⟩⟩]
def state72 : List Endpoint := [⟨258, true, (93703/250000)⟩, ⟨245, true, (165421/500000)⟩, ⟨239, true, (377139/1000000)⟩, ⟨18, true, (75727/200000)⟩, ⟨45, true, (67439/200000)⟩, ⟨39, true, (427891/1000000)⟩, ⟨479, false, (188709/500000)⟩, ⟨137, true, (5431/31250)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 63, [16, 71, 15], ⟨349, true, (234329/500000)⟩⟩, ⟨.polynomial 89, [42, 15, 65], ⟨138, true, (386879/1000000)⟩⟩, ⟨.polynomial 65, [74, 16, 64], ⟨378, true, (157863/500000)⟩⟩, ⟨.polynomial 66, [17, 74, 43], ⟨389, true, (193211/500000)⟩⟩, ⟨.polynomial 69, [41, 26, 67], ⟨158, true, (225709/500000)⟩⟩, ⟨.polynomial 72, [90, 89, 47, 8, 64], ⟨15, true, (33927/250000)⟩⟩, ⟨.polynomial 73, [87, 84, 8, 49, 62], ⟨234, true, (2563/20000)⟩⟩, ⟨.polynomial 10, [0, 35, 87, 80, 33], ⟨248, true, (126757/1000000)⟩⟩]
def state73 : List Endpoint := [⟨248, true, (126757/1000000)⟩, ⟨234, true, (2563/20000)⟩, ⟨15, true, (33927/250000)⟩, ⟨158, true, (225709/500000)⟩, ⟨389, true, (193211/500000)⟩, ⟨378, true, (157863/500000)⟩, ⟨138, true, (386879/1000000)⟩, ⟨349, true, (234329/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 86, [9, 35, 88, 76, 65], ⟨145, true, (138937/1000000)⟩⟩, ⟨.polynomial 75, [13, 75, 3, 77, 59], ⟨59, true, (5749/40000)⟩⟩, ⟨.polynomial 76, [79, 76, 78, 5, 60], ⟨589, true, (8273/50000)⟩⟩, ⟨.polynomial 90, [76, 4, 83, 91, 18, 90, 43], ⟨136, true, (2053/12500)⟩⟩, ⟨.polynomial 87, [74, 90, 22, 91, 73, 4, 44], ⟨689, true, (40943/250000)⟩⟩, ⟨.polynomial 91, [41, 32, 11, 92, 86, 47, 39], ⟨268, true, (60737/500000)⟩⟩, ⟨.polynomial 78, [14, 84, 3, 32, 63, 11, 70], ⟨357, true, (184303/1000000)⟩⟩, ⟨.polynomial 79, [77, 20, 48, 86, 98, 85, 68], ⟨67, true, (23377/200000)⟩⟩]
def state74 : List Endpoint := [⟨67, true, (23377/200000)⟩, ⟨357, true, (184303/1000000)⟩, ⟨268, true, (60737/500000)⟩, ⟨689, true, (40943/250000)⟩, ⟨136, true, (2053/12500)⟩, ⟨589, true, (8273/50000)⟩, ⟨59, true, (5749/40000)⟩, ⟨145, true, (138937/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨67, true, (23377/200000)⟩, ⟨357, true, (184303/1000000)⟩, ⟨268, true, (60737/500000)⟩, ⟨689, true, (40943/250000)⟩, ⟨136, true, (2053/12500)⟩, ⟨59, true, (5749/40000)⟩, ⟨145, true, (138937/1000000)⟩, ⟨248, true, (126757/1000000)⟩, ⟨234, true, (2563/20000)⟩, ⟨389, true, (193211/500000)⟩, ⟨378, true, (157863/500000)⟩, ⟨349, true, (234329/500000)⟩, ⟨239, true, (377139/1000000)⟩, ⟨18, true, (75727/200000)⟩, ⟨479, false, (188709/500000)⟩, ⟨568, false, (93373/250000)⟩, ⟨789, true, (172351/1000000)⟩, ⟨469, false, (119393/250000)⟩, ⟨146, false, (91843/200000)⟩, ⟨368, true, (64863/500000)⟩, ⟨269, false, (57851/125000)⟩, ⟨578, true, (120701/500000)⟩, ⟨79, true, (24657/200000)⟩, ⟨148, true, (174057/500000)⟩, ⟨146, true, (75611/250000)⟩, ⟨269, true, (305923/1000000)⟩, ⟨128, true, (98273/200000)⟩, ⟨169, true, (157001/500000)⟩, ⟨179, true, (64001/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 15, 18, 19, 22, 24, 26, 28, 29, 30, 33, 38, 41, 44, 45, 46, 47, 63, 64, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 24, [24, 44, 42, 11, 43, 45, 32], ⟨467, true, (23293/200000)⟩⟩, ⟨.polynomial 25, [44, 10, 41, 12, 24, 45, 33], ⟨478, true, (162169/1000000)⟩⟩, ⟨.polynomial 27, [53, 30, 27, 45, 52, 44, 19], ⟨127, true, (109823/500000)⟩⟩, ⟨.polynomial 81, [41, 29, 52, 44, 28, 43, 32], ⟨267, true, (23999/200000)⟩⟩, ⟨.polynomial 82, [63, 43, 5, 59, 62, 23, 19], ⟨37, true, (211653/1000000)⟩⟩, ⟨.polynomial 83, [57, 43, 29, 54, 56, 33, 19], ⟨126, true, (69269/250000)⟩⟩, ⟨.polynomial 84, [6, 61, 45], ⟨78, true, (60577/200000)⟩⟩, ⟨.polynomial 88, [7, 29, 45], ⟨69, true, (33317/100000)⟩⟩]
def state75 : List Endpoint := [⟨69, true, (33317/100000)⟩, ⟨78, true, (60577/200000)⟩, ⟨126, true, (69269/250000)⟩, ⟨37, true, (211653/1000000)⟩, ⟨267, true, (23999/200000)⟩, ⟨127, true, (109823/500000)⟩, ⟨478, true, (162169/1000000)⟩, ⟨467, true, (23293/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 39, [43, 5, 51], ⟨247, false, (563849/1000000)⟩⟩, ⟨.polynomial 92, [3, 11, 50], ⟨128, true, (9831/20000)⟩⟩, ⟨.polynomial 43, [6, 59, 48], ⟨269, true, (61199/200000)⟩⟩, ⟨.polynomial 45, [54, 10, 53], ⟨146, true, (60493/200000)⟩⟩, ⟨.polynomial 46, [55, 10, 52], ⟨148, true, (348169/1000000)⟩⟩, ⟨.polynomial 49, [40, 33], ⟨129, true, (85973/500000)⟩⟩, ⟨.polynomial 51, [41, 32], ⟨149, true, (173049/1000000)⟩⟩, ⟨.polynomial 52, [21], ⟨134, false, (861063/1000000)⟩⟩]
def state76 : List Endpoint := [⟨134, false, (861063/1000000)⟩, ⟨149, true, (173049/1000000)⟩, ⟨129, true, (85973/500000)⟩, ⟨148, true, (348169/1000000)⟩, ⟨146, true, (60493/200000)⟩, ⟨269, true, (61199/200000)⟩, ⟨128, true, (9831/20000)⟩, ⟨247, false, (563849/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [53, 37, 9, 74, 21, 70], ⟨79, true, (61651/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 20, 9, 72, 78, 70, 29], ⟨236, true, (30787/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 34, 1, 11, 79, 71, 30], ⟨237, true, (47797/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 7, 13, 70, 53, 5], ⟨269, false, (92557/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 8, 14, 71, 28, 67], ⟨346, true, (117859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [56, 9, 15, 72, 71, 6], ⟨469, true, (5157/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [13, 21, 18, 73, 75, 68, 32], ⟨368, true, (25947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 1, 12, 74, 58, 8], ⟨146, false, (229569/500000)⟩⟩]
def state77 : List Endpoint := [⟨146, false, (229569/500000)⟩, ⟨368, true, (25947/200000)⟩, ⟨469, true, (5157/20000)⟩, ⟨346, true, (117859/1000000)⟩, ⟨269, false, (92557/200000)⟩, ⟨237, true, (47797/250000)⟩, ⟨236, true, (30787/250000)⟩, ⟨79, true, (61651/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨146, false, (229569/500000)⟩, ⟨368, true, (25947/200000)⟩, ⟨469, true, (5157/20000)⟩, ⟨346, true, (117859/1000000)⟩, ⟨269, false, (92557/200000)⟩, ⟨237, true, (47797/250000)⟩, ⟨236, true, (30787/250000)⟩, ⟨79, true, (61651/500000)⟩, ⟨134, false, (861063/1000000)⟩, ⟨148, true, (348169/1000000)⟩, ⟨146, true, (60493/200000)⟩, ⟨269, true, (61199/200000)⟩, ⟨128, true, (9831/20000)⟩, ⟨247, false, (563849/1000000)⟩, ⟨78, true, (60577/200000)⟩, ⟨126, true, (69269/250000)⟩, ⟨37, true, (211653/1000000)⟩, ⟨267, true, (23999/200000)⟩, ⟨467, true, (23293/200000)⟩, ⟨268, true, (60737/500000)⟩, ⟨689, true, (40943/250000)⟩, ⟨136, true, (2053/12500)⟩, ⟨248, true, (126757/1000000)⟩, ⟨18, true, (75727/200000)⟩, ⟨169, true, (157001/500000)⟩, ⟨179, true, (64001/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 26, 27, 28, 31, 37, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [31, 2, 11, 46, 31], ⟨469, false, (191/400)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [5, 34, 45, 18, 44, 21], ⟨789, true, (1379/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [32, 22, 13, 21, 55, 25, 53], ⟨16, true, (96359/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [3, 40, 21, 41, 30, 2], ⟨479, false, (188681/500000)⟩⟩, ⟨.polynomial 53, [20, 11, 43], ⟨39, true, (85591/200000)⟩⟩, ⟨.polynomial 55, [2, 55, 41], ⟨18, true, (189359/500000)⟩⟩, ⟨.polynomial 57, [11, 50, 45], ⟨239, true, (94297/250000)⟩⟩, ⟨.polynomial 63, [10, 47, 9], ⟨349, true, (468709/1000000)⟩⟩]
def state78 : List Endpoint := [⟨349, true, (468709/1000000)⟩, ⟨239, true, (94297/250000)⟩, ⟨18, true, (189359/500000)⟩, ⟨39, true, (85591/200000)⟩, ⟨479, false, (188681/500000)⟩, ⟨16, true, (96359/500000)⟩, ⟨789, true, (1379/8000)⟩, ⟨469, false, (191/400)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 89, [29, 9, 44], ⟨138, true, (15479/40000)⟩⟩, ⟨.polynomial 73, [57, 54, 2, 31, 39], ⟨234, true, (16023/125000)⟩⟩, ⟨.polynomial 10, [0, 19, 57, 51, 18], ⟨248, true, (126787/1000000)⟩⟩, ⟨.polynomial 87, [45, 56, 9, 57, 44, 0, 24], ⟨689, true, (163809/1000000)⟩⟩, ⟨.polynomial 91, [21, 18, 3, 58, 53, 27, 20], ⟨268, true, (30379/250000)⟩⟩, ⟨.polynomial 79, [47, 8, 27, 53, 63, 52, 41], ⟨67, true, (58449/500000)⟩⟩, ⟨.polynomial 24, [24, 53, 51, 6, 52, 54, 43], ⟨467, true, (4659/40000)⟩⟩, ⟨.polynomial 81, [48, 27, 59, 51, 26, 50, 41], ⟨267, true, (120029/1000000)⟩⟩]
def state79 : List Endpoint := [⟨267, true, (120029/1000000)⟩, ⟨467, true, (4659/40000)⟩, ⟨67, true, (58449/500000)⟩, ⟨268, true, (30379/250000)⟩, ⟨689, true, (163809/1000000)⟩, ⟨248, true, (126787/1000000)⟩, ⟨234, true, (16023/125000)⟩, ⟨138, true, (15479/40000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨267, true, (120029/1000000)⟩, ⟨467, true, (4659/40000)⟩, ⟨67, true, (58449/500000)⟩, ⟨268, true, (30379/250000)⟩, ⟨689, true, (163809/1000000)⟩, ⟨234, true, (16023/125000)⟩, ⟨239, true, (94297/250000)⟩, ⟨18, true, (189359/500000)⟩, ⟨479, false, (188681/500000)⟩, ⟨269, false, (92557/200000)⟩, ⟨146, true, (60493/200000)⟩, ⟨169, true, (157001/500000)⟩, ⟨179, true, (64001/500000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 6, 9, 10, 12, 20, 26, 40, 41, 46, 47, 48, 49, 50, 53, 54, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 83, [25, 16, 10, 22, 24, 12, 8], ⟨126, true, (138561/500000)⟩⟩, ⟨.polynomial 84, [3, 28, 18], ⟨78, true, (151449/500000)⟩⟩, ⟨.polynomial 42, [2, 5, 19], ⟨278, true, (66909/200000)⟩⟩, ⟨.polynomial 43, [3, 25, 19], ⟨269, true, (306029/1000000)⟩⟩, ⟨.polynomial 45, [23, 5, 22], ⟨146, true, (12099/40000)⟩⟩, ⟨.polynomial 49, [16, 14], ⟨129, true, (171953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [21, 1, 5, 30, 20, 0], ⟨269, false, (18511/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [22, 2, 6, 31, 12, 27], ⟨346, true, (7367/62500)⟩⟩]
def state80 : List Endpoint := [⟨346, true, (7367/62500)⟩, ⟨269, false, (18511/40000)⟩, ⟨129, true, (171953/1000000)⟩, ⟨146, true, (12099/40000)⟩, ⟨269, true, (306029/1000000)⟩, ⟨278, true, (66909/200000)⟩, ⟨78, true, (151449/500000)⟩, ⟨126, true, (138561/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [1, 24, 30, 8, 29, 12], ⟨789, true, (86193/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [22, 0, 31, 6, 39, 16, 37], ⟨17, true, (24663/200000)⟩⟩]
def state81 : List Endpoint := [⟨17, true, (24663/200000)⟩, ⟨789, true, (86193/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-189359/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-94297/250000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-7367/62500),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-24663/200000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-12099/40000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-151449/500000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-306029/1000000),[])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation15
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation15
def factor15 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor16 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (189359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((189359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (94297/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((94297/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (7367/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((7367/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (24663/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((24663/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (12099/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((12099/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (151449/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((151449/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (306029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((306029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation15.terms (by simpa [CoordinateRelation15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(92793/200000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((214767/500000),(411449/500000)), ((43301/200000),(28701/50000)), ((43301/200000),(579293/1000000)), ((426403/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(92793/200000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(497777/1000000)), ((31/251),(57997/125000)), ((26799/50000),(220/251)), ((536007/1000000),(220/251)), ((26799/50000),(220/251)), ((107207/200000),(220/251)), ((103447/250000),(83137/100000)), ((43301/200000),(291371/500000)), ((1281/10000),(36263/62500)), ((425231/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(463993/1000000)), ((31/251),(463993/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(463993/1000000)⟩, ⟨1,0,false,(497777/1000000)⟩, ⟨2,1,false,(499307/1000000)⟩, ⟨3,1,false,(57997/125000)⟩, ⟨3,10,true,(163501/200000)⟩, ⟨4,12,false,(463993/1000000)⟩, ⟨5,5,true,(107207/200000)⟩, ⟨6,3,true,(536007/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(497777/1000000)), ((31/251),(57997/125000)), ((26799/50000),(220/251)), ((536007/1000000),(220/251)), ((536007/1000000),(220/251)), ((107207/200000),(220/251)), ((214767/500000),(824127/1000000)), ((43301/200000),(28701/50000)), ((43301/200000),(115861/200000)), ((426403/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(463993/1000000)), ((31/251),(463993/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(824127/1000000)⟩, ⟨8,8,true,(163767/1000000)⟩, ⟨9,7,false,(28701/50000)⟩, ⟨10,8,true,(43301/200000)⟩, ⟨11,9,true,(426403/1000000)⟩, ⟨12,6,true,(214767/500000)⟩, ⟨13,4,true,(536007/1000000)⟩, ⟨14,8,false,(115861/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(57997/125000)), ((31/251),(92793/200000)), ((536007/1000000),(220/251)), ((67003/125000),(220/251)), ((67003/125000),(220/251)), ((107207/200000),(220/251)), ((214767/500000),(411449/500000)), ((43301/200000),(28701/50000)), ((43301/200000),(115861/200000)), ((426403/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(57997/125000)), ((31/251),(57997/125000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨15,2,true,(536007/1000000)⟩, ⟨0,11,false,(57997/125000)⟩, ⟨16,0,false,(57997/125000)⟩, ⟨3,1,false,(92793/200000)⟩, ⟨4,12,false,(57997/125000)⟩, ⟨6,3,true,(67003/125000)⟩, ⟨7,6,false,(411449/500000)⟩, ⟨13,4,true,(67003/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨14,8,false,(579293/1000000)⟩, ⟨15,2,true,(67003/125000)⟩, ⟨0,11,false,(92793/200000)⟩, ⟨16,0,false,(92793/200000)⟩, ⟨4,12,false,(92793/200000)⟩, ⟨6,3,true,(107207/200000)⟩, ⟨13,4,true,(107207/200000)⟩, ⟨15,2,true,(107207/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((441972568019/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-677979852943/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2235743284587/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((18781/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((8112929/315005000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-705532652943/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((956869391671/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((34431/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2119796385027/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((21629/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-207768694247/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-115581904997/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb18 := (Bracket.fact (3,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb19 := (Bracket.fact (8,1,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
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

def seeds : List Endpoint := [⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨139, false, (6579854846901/10040000000000)⟩, ⟨138, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (10402022333/12600200000)⟩, ⟨38, false, (92793/200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10402022333/12600200000)⟩, ⟨29, false, (92793/200000)⟩, ⟨25, false, (6579854846901/10040000000000)⟩, ⟨24, false, (6579854846901/10040000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 9 2 4 1 6
def clause : Clause := [[(1,[124, 569]), (-1,[146, 259]), (-1,[126, 459]), (-1,[246, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 2 4 6 9
def clause : Clause := [[(-1,[246, 189]), (1,[469, 128]), (-1,[269, 148]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 6 2 3 7 9
def clause : Clause := [[(1,[237, 169]), (-1,[379, 126]), (-1,[279, 136]), (-1,[239, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (-1,[178, 469]), (1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(-1,[16, 679]), (1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(1,[267, 689]), (-1,[268, 679]), (-1,[269, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (4,5,9,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 79, 72], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [15, 75, 27], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [14, 68, 44], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [14, 69, 61], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [92, 82, 91, 88, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [90, 77, 89, 84, 21], ⟨37, true, (90247/500000)⟩⟩, ⟨.polynomial 6, [85, 77, 83, 78, 22], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [95, 74, 93, 77, 32], ⟨123, true, (111679/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (111679/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90247/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩, ⟨69, false, (138099/200000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 66, 74, 67, 19], ⟨126, true, (230777/1000000)⟩⟩, ⟨.polynomial 9, [75, 64, 74, 67, 20], ⟨268, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [2, 63, 79, 64, 15], ⟨234, true, (11433/100000)⟩⟩, ⟨.polynomial 11, [0, 53, 77, 65, 23], ⟨346, true, (110029/1000000)⟩⟩, ⟨.polynomial 12, [1, 52, 79, 65, 19], ⟨248, true, (110029/1000000)⟩⟩, ⟨.polynomial 13, [0, 56, 77, 57, 26], ⟨489, true, (7131/62500)⟩⟩, ⟨.polynomial 14, [80, 53, 78, 56, 26], ⟨469, true, (230777/1000000)⟩⟩, ⟨.polynomial 15, [93, 58, 92, 59, 33], ⟨589, true, (111679/1000000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (111679/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (7131/62500)⟩, ⟨248, true, (110029/1000000)⟩, ⟨346, true, (110029/1000000)⟩, ⟨234, true, (11433/100000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨126, true, (230777/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 47, 68, 57, 18], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 17, [98, 75, 90, 83, 13], ⟨26, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [84, 55, 81, 60, 15], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 19, [98, 76, 91, 81, 18], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 20, [89, 6, 75, 73, 23], ⟨248, true, (114673/1000000)⟩⟩, ⟨.polynomial 21, [96, 5, 92, 56, 21], ⟨59, true, (11433/100000)⟩⟩, ⟨.polynomial 22, [70, 0, 68, 101, 69, 100, 43], ⟨789, true, (8727/62500)⟩⟩, ⟨.polynomial 23, [89, 98, 8, 109, 81, 105, 34], ⟨16, true, (123163/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (123163/1000000)⟩, ⟨789, true, (8727/62500)⟩, ⟨59, true, (11433/100000)⟩, ⟨248, true, (114673/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 13, 73, 91, 75, 90, 35], ⟨136, true, (8727/62500)⟩⟩, ⟨.polynomial 25, [58, 89, 54, 91, 57, 4, 37], ⟨689, true, (139741/1000000)⟩⟩, ⟨.polynomial 26, [93, 75, 68, 94, 92, 77, 23], ⟨349, true, (16683/50000)⟩⟩, ⟨.polynomial 27, [69, 74, 61, 0, 68, 76, 31], ⟨467, true, (100137/1000000)⟩⟩, ⟨.polynomial 28, [69, 74, 59, 1, 68, 75, 32], ⟨478, true, (126531/1000000)⟩⟩, ⟨.polynomial 29, [71, 90, 20, 72, 95, 64, 41], ⟨569, true, (123163/1000000)⟩⟩, ⟨.polynomial 30, [96, 60, 88, 71, 94, 64, 26], ⟨127, true, (196509/1000000)⟩⟩, ⟨.polynomial 31, [58, 107, 24, 64, 104, 62, 31], ⟨67, true, (93833/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (93833/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨569, true, (123163/1000000)⟩, ⟨478, true, (126531/1000000)⟩, ⟨467, true, (100137/1000000)⟩, ⟨349, true, (16683/50000)⟩, ⟨689, true, (139741/1000000)⟩, ⟨136, true, (8727/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 92, 88, 84, 100, 63, 32], ⟨237, true, (4751/40000)⟩⟩, ⟨.polynomial 33, [99, 62, 91, 73, 97, 66, 29], ⟨128, true, (16683/50000)⟩⟩, ⟨.polynomial 34, [61, 0, 90, 67, 92, 65, 34], ⟨267, true, (100137/1000000)⟩⟩, ⟨.polynomial 35, [113, 62, 19, 3, 13, 63, 49], ⟨567, true, (97723/1000000)⟩⟩, ⟨.polynomial 36, [115, 10, 108, 6, 114, 63, 34], ⟨578, true, (81029/500000)⟩⟩, ⟨.polynomial 37, [19, 118, 103], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [59, 32, 117], ⟨357, false, (603001/1000000)⟩⟩, ⟨.polynomial 39, [33, 32, 86], ⟨39, true, (376733/1000000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (376733/1000000)⟩, ⟨357, false, (603001/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨578, true, (81029/500000)⟩, ⟨567, true, (97723/1000000)⟩, ⟨267, true, (100137/1000000)⟩, ⟨128, true, (16683/50000)⟩, ⟨237, true, (4751/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨39, true, (376733/1000000)⟩, ⟨357, false, (603001/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨578, true, (81029/500000)⟩, ⟨567, true, (97723/1000000)⟩, ⟨267, true, (100137/1000000)⟩, ⟨237, true, (4751/40000)⟩, ⟨67, true, (93833/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨478, true, (126531/1000000)⟩, ⟨467, true, (100137/1000000)⟩, ⟨689, true, (139741/1000000)⟩, ⟨136, true, (8727/62500)⟩, ⟨16, true, (123163/1000000)⟩, ⟨789, true, (8727/62500)⟩, ⟨59, true, (11433/100000)⟩, ⟨248, true, (114673/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (7131/62500)⟩, ⟨346, true, (110029/1000000)⟩, ⟨234, true, (11433/100000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90247/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (10402022333/12600200000)⟩, ⟨38, false, (92793/200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10402022333/12600200000)⟩, ⟨29, false, (92793/200000)⟩, ⟨25, false, (6579854846901/10040000000000)⟩, ⟨24, false, (6579854846901/10040000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 35, 40, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 71, 72, 73, 74, 75, 76, 78, 81, 83, 84, 85, 87, 88, 89, 90, 93, 94, 95, 96, 101, 102, 103, 104, 106, 107, 109, 111, 114, 115, 118, 119, 120, 121, 123, 125, 126, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [86, 44, 3], ⟨78, false, (621437/1000000)⟩⟩, ⟨.polynomial 41, [14, 84, 59], ⟨18, true, (309163/1000000)⟩⟩, ⟨.polynomial 42, [9, 85, 57], ⟨78, true, (279833/1000000)⟩⟩, ⟨.polynomial 43, [86, 45, 14], ⟨69, false, (321877/500000)⟩⟩, ⟨.polynomial 44, [10, 78, 71], ⟨239, true, (12191/40000)⟩⟩, ⟨.polynomial 45, [84, 82, 23], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 46, [46, 85, 33], ⟨146, false, (276359/500000)⟩⟩, ⟨.polynomial 47, [86, 12, 17], ⟨247, true, (146637/500000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (146637/500000)⟩, ⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (12191/40000)⟩, ⟨69, false, (321877/500000)⟩, ⟨78, true, (279833/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨78, false, (621437/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [87, 47, 30], ⟨269, false, (276359/500000)⟩⟩, ⟨.polynomial 49, [14, 35, 64], ⟨278, true, (37047/125000)⟩⟩, ⟨.polynomial 50, [15, 84, 64], ⟨269, true, (286137/1000000)⟩⟩, ⟨.polynomial 51, [0, 48, 22], ⟨268, false, (450617/1000000)⟩⟩, ⟨.polynomial 52, [36, 82, 22], ⟨347, true, (151583/500000)⟩⟩, ⟨.polynomial 53, [76, 23, 72], ⟨146, true, (286137/1000000)⟩⟩, ⟨.polynomial 54, [77, 23, 70], ⟨148, true, (312531/1000000)⟩⟩, ⟨.polynomial 55, [76, 18, 71], ⟨158, true, (174029/500000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (174029/500000)⟩, ⟨148, true, (312531/1000000)⟩, ⟨146, true, (286137/1000000)⟩, ⟨347, true, (151583/500000)⟩, ⟨268, false, (450617/1000000)⟩, ⟨269, true, (286137/1000000)⟩, ⟨278, true, (37047/125000)⟩, ⟨269, false, (276359/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [84, 15], ⟨38, true, (109517/1000000)⟩⟩, ⟨.polynomial 57, [74, 8], ⟨129, true, (64129/500000)⟩⟩, ⟨.polynomial 58, [86, 19], ⟨358, true, (22909/200000)⟩⟩, ⟨.polynomial 59, [6, 55], ⟨357, true, (165669/1000000)⟩⟩, ⟨.polynomial 60, [77, 13], ⟨149, true, (64129/500000)⟩⟩, ⟨.polynomial 61, [93], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [75, 101, 110, 41, 74, 68], ⟨56, false, (112473/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [75, 99, 109, 40, 76, 64], ⟨247, false, (112473/200000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨357, true, (165669/1000000)⟩, ⟨358, true, (22909/200000)⟩, ⟨129, true, (64129/500000)⟩, ⟨38, true, (109517/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [73, 4, 110, 53, 72, 58], ⟨378, false, (414737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 92, 53, 54, 110, 6, 46], ⟨578, true, (177637/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 30, 33, 112, 110, 86, 83], ⟨179, true, (123759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [71, 1, 24, 113, 117, 10], ⟨37, true, (45689/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [72, 2, 25, 114, 72], ⟨78, false, (302929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [73, 3, 26, 115, 44, 111], ⟨79, true, (55069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [74, 4, 27, 116, 80, 66, 101], ⟨347, false, (153161/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [75, 5, 28, 117, 80, 12], ⟨357, false, (122877/250000)⟩⟩]
def state8 : List Endpoint := [⟨357, false, (122877/250000)⟩, ⟨347, false, (153161/250000)⟩, ⟨79, true, (55069/500000)⟩, ⟨78, false, (302929/500000)⟩, ⟨37, true, (45689/250000)⟩, ⟨179, true, (123759/1000000)⟩, ⟨578, true, (177637/1000000)⟩, ⟨378, false, (414737/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [76, 6, 29, 118, 76], ⟨578, false, (251831/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 91, 116, 46, 122, 99, 98], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [77, 92, 117, 47, 119, 18], ⟨568, true, (64351/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [31, 89, 5, 42, 124, 1, 99], ⟨457, true, (24889/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [32, 90, 6, 43, 121, 1, 57], ⟨578, true, (49679/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,8, true⟩, [8, 92, 120, 44, 8], ⟨68, false, (16761/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 93, 121, 45, 127, 2, 103], ⟨456, true, (63189/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [10, 94, 122, 46, 124, 2], ⟨568, true, (137033/1000000)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (137033/1000000)⟩, ⟨456, true, (63189/500000)⟩, ⟨68, false, (16761/40000)⟩, ⟨578, true, (49679/250000)⟩, ⟨457, true, (24889/200000)⟩, ⟨568, true, (64351/500000)⟩, ⟨456, true, (5987/50000)⟩, ⟨578, false, (251831/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, true, (137033/1000000)⟩, ⟨456, true, (63189/500000)⟩, ⟨68, false, (16761/40000)⟩, ⟨578, true, (49679/250000)⟩, ⟨578, false, (251831/500000)⟩, ⟨357, false, (122877/250000)⟩, ⟨347, false, (153161/250000)⟩, ⟨79, true, (55069/500000)⟩, ⟨37, true, (45689/250000)⟩, ⟨179, true, (123759/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨38, true, (109517/1000000)⟩, ⟨148, true, (312531/1000000)⟩, ⟨146, true, (286137/1000000)⟩, ⟨347, true, (151583/500000)⟩, ⟨268, false, (450617/1000000)⟩, ⟨269, true, (286137/1000000)⟩, ⟨278, true, (37047/125000)⟩, ⟨247, true, (146637/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (12191/40000)⟩, ⟨78, true, (279833/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨39, true, (376733/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨267, true, (100137/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨467, true, (100137/1000000)⟩, ⟨689, true, (139741/1000000)⟩, ⟨136, true, (8727/62500)⟩, ⟨789, true, (8727/62500)⟩, ⟨59, true, (11433/100000)⟩, ⟨248, true, (114673/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨489, true, (7131/62500)⟩, ⟨234, true, (11433/100000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨39, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 28, 29, 30, 32, 34, 35, 37, 38, 40, 42, 45, 48, 50, 51, 52, 54, 55, 56, 60, 63, 65, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 87, 89, 91, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 35, 7, 26, 93, 84, 25], ⟨237, true, (40153/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [53, 19, 42, 83, 59, 56, 88], ⟨69, false, (610043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [54, 20, 43, 84, 54], ⟨126, false, (248679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [55, 21, 44, 85, 54, 18], ⟨269, false, (483749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 22, 45, 86, 44, 79], ⟨346, true, (1387/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [57, 23, 46, 87, 86, 19], ⟨469, true, (240169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 24, 47, 88, 84, 74, 70], ⟨569, true, (3843/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [59, 25, 48, 89, 57, 51], ⟨169, false, (414737/1000000)⟩⟩]
def state10 : List Endpoint := [⟨169, false, (414737/1000000)⟩, ⟨569, true, (3843/25000)⟩, ⟨469, true, (240169/1000000)⟩, ⟨346, true, (1387/12500)⟩, ⟨269, false, (483749/1000000)⟩, ⟨126, false, (248679/500000)⟩, ⟨69, false, (610043/1000000)⟩, ⟨237, true, (40153/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 75, 39, 31, 86, 76, 72], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 41, 39, 91, 93, 83, 80], ⟨368, true, (123759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 4, 31, 92, 93, 25], ⟨126, true, (240169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [62, 5, 32, 93, 48, 87], ⟨268, true, (3471/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 6, 33, 94, 64, 26], ⟨146, false, (483749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [64, 7, 34, 95, 64], ⟨469, false, (248679/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [10, 73, 91, 44, 56, 16, 67], ⟨78, false, (120039/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [11, 74, 92, 45, 35, 64], ⟨278, false, (156529/250000)⟩⟩]
def state11 : List Endpoint := [⟨278, false, (156529/250000)⟩, ⟨78, false, (120039/200000)⟩, ⟨469, false, (248679/500000)⟩, ⟨146, false, (483749/1000000)⟩, ⟨268, true, (3471/31250)⟩, ⟨126, true, (240169/1000000)⟩, ⟨368, true, (123759/1000000)⟩, ⟨579, true, (22547/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [12, 75, 93, 46, 40, 17, 84], ⟨457, true, (137071/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 76, 94, 47, 93, 50], ⟨789, true, (32057/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 78, 6, 48, 42, 1, 87], ⟨456, true, (12991/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [68, 52, 40, 7, 111, 46, 106], ⟨16, true, (163567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [69, 2, 97, 42, 69], ⟨278, false, (62321/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [68, 39, 55, 16, 69, 34], ⟨456, false, (74011/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [69, 89, 60, 41, 115, 51, 114], ⟨27, true, (59927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [29, 55, 96, 18, 116, 52, 0], ⟨26, true, (25519/200000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (25519/200000)⟩, ⟨27, true, (59927/500000)⟩, ⟨456, false, (74011/200000)⟩, ⟨278, false, (62321/100000)⟩, ⟨16, true, (163567/1000000)⟩, ⟨456, true, (12991/100000)⟩, ⟨789, true, (32057/200000)⟩, ⟨457, true, (137071/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [34, 84, 14, 97, 40, 9], ⟨68, false, (9577/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [35, 85, 15, 98, 53, 32, 110], ⟨69, true, (300843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [36, 86, 16, 99, 110, 5], ⟨268, false, (322861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [37, 87, 17, 100, 33, 101], ⟨346, false, (158517/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [38, 88, 18, 101, 74, 32], ⟨568, false, (19091/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 92, 61, 96, 58, 121, 5], ⟨27, true, (27461/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [17, 93, 62, 97, 77, 2], ⟨347, false, (120087/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [18, 94, 63, 98, 106, 65], ⟨137, true, (20033/125000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (20033/125000)⟩, ⟨347, false, (120087/200000)⟩, ⟨27, true, (27461/200000)⟩, ⟨568, false, (19091/50000)⟩, ⟨346, false, (158517/500000)⟩, ⟨268, false, (322861/1000000)⟩, ⟨69, true, (300843/1000000)⟩, ⟨68, false, (9577/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, true, (20033/125000)⟩, ⟨347, false, (120087/200000)⟩, ⟨27, true, (27461/200000)⟩, ⟨568, false, (19091/50000)⟩, ⟨268, false, (322861/1000000)⟩, ⟨69, true, (300843/1000000)⟩, ⟨68, false, (9577/31250)⟩, ⟨456, false, (74011/200000)⟩, ⟨16, true, (163567/1000000)⟩, ⟨456, true, (12991/100000)⟩, ⟨789, true, (32057/200000)⟩, ⟨457, true, (137071/1000000)⟩, ⟨469, false, (248679/500000)⟩, ⟨146, false, (483749/1000000)⟩, ⟨268, true, (3471/31250)⟩, ⟨126, true, (240169/1000000)⟩, ⟨368, true, (123759/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨569, true, (3843/25000)⟩, ⟨469, true, (240169/1000000)⟩, ⟨346, true, (1387/12500)⟩, ⟨269, false, (483749/1000000)⟩, ⟨126, false, (248679/500000)⟩, ⟨69, false, (610043/1000000)⟩, ⟨237, true, (40153/250000)⟩, ⟨568, true, (137033/1000000)⟩, ⟨578, true, (49679/250000)⟩, ⟨357, false, (122877/250000)⟩, ⟨79, true, (55069/500000)⟩, ⟨37, true, (45689/250000)⟩, ⟨179, true, (123759/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨38, true, (109517/1000000)⟩, ⟨148, true, (312531/1000000)⟩, ⟨146, true, (286137/1000000)⟩, ⟨269, true, (286137/1000000)⟩, ⟨467, true, (100137/1000000)⟩, ⟨59, true, (11433/100000)⟩, ⟨248, true, (114673/1000000)⟩, ⟨489, true, (7131/62500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨39, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 64, 68, 69, 71, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [13, 65, 42, 69, 35, 7], ⟨457, false, (285653/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [19, 62, 32, 66, 9, 6], ⟨67, true, (52069/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,4, false⟩, [20, 63, 33, 67, 85, 84, 83], ⟨247, true, (181267/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [21, 64, 34, 68, 26, 55], ⟨127, false, (47293/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [22, 65, 35, 69, 19, 45], ⟨267, true, (59009/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [23, 66, 36, 70, 45, 25], ⟨467, true, (59009/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [24, 67, 37, 71, 45, 74, 51], ⟨478, true, (146957/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [25, 68, 38, 72, 54, 19], ⟨479, false, (47293/125000)⟩⟩]
def state14 : List Endpoint := [⟨479, false, (47293/125000)⟩, ⟨478, true, (146957/1000000)⟩, ⟨467, true, (59009/500000)⟩, ⟨267, true, (59009/500000)⟩, ⟨127, false, (47293/125000)⟩, ⟨247, true, (181267/500000)⟩, ⟨67, true, (52069/500000)⟩, ⟨457, false, (285653/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 62, [10, 97, 87], ⟨25, true, (64661/200000)⟩⟩, ⟨.polynomial 63, [39, 38, 81], ⟨39, true, (192947/500000)⟩⟩, ⟨.polynomial 64, [100, 99, 21], ⟨45, true, (323071/1000000)⟩⟩, ⟨.polynomial 0, [67, 100, 38], ⟨78, false, (584779/1000000)⟩⟩, ⟨.polynomial 65, [20, 98, 76], ⟨18, true, (349567/1000000)⟩⟩, ⟨.polynomial 66, [11, 99, 75], ⟨78, true, (145069/500000)⟩⟩, ⟨.polynomial 67, [39, 92, 86], ⟨239, true, (86653/250000)⟩⟩, ⟨.polynomial 68, [97, 95, 24], ⟨245, true, (31591/100000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (31591/100000)⟩, ⟨239, true, (86653/250000)⟩, ⟨78, true, (145069/500000)⟩, ⟨18, true, (349567/1000000)⟩, ⟨78, false, (584779/1000000)⟩, ⟨45, true, (323071/1000000)⟩, ⟨39, true, (192947/500000)⟩, ⟨25, true, (64661/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 69, [96, 30, 42], ⟨258, true, (68221/200000)⟩⟩, ⟨.polynomial 70, [96, 95, 34], ⟨259, true, (59747/200000)⟩⟩, ⟨.polynomial 71, [13, 96, 79], ⟨269, true, (152009/500000)⟩⟩, ⟨.polynomial 72, [40, 93, 13], ⟨347, true, (160989/500000)⟩⟩, ⟨.polynomial 73, [94, 36, 82], ⟨378, true, (309759/1000000)⟩⟩, ⟨.polynomial 74, [90, 15, 86], ⟨146, true, (152009/500000)⟩⟩, ⟨.polynomial 75, [91, 15, 85], ⟨148, true, (332957/1000000)⟩⟩, ⟨.polynomial 76, [90, 50, 86], ⟨158, true, (96179/250000)⟩⟩]
def state16 : List Endpoint := [⟨158, true, (96179/250000)⟩, ⟨148, true, (332957/1000000)⟩, ⟨146, true, (152009/500000)⟩, ⟨378, true, (309759/1000000)⟩, ⟨347, true, (160989/500000)⟩, ⟨269, true, (152009/500000)⟩, ⟨259, true, (59747/200000)⟩, ⟨258, true, (68221/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 77, [89, 55, 85], ⟨169, true, (309759/1000000)⟩⟩, ⟨.polynomial 78, [88, 56, 35], ⟨189, true, (94261/250000)⟩⟩, ⟨.polynomial 4, [119, 114, 17, 64, 85], ⟨28, true, (114033/1000000)⟩⟩, ⟨.polynomial 79, [115, 114, 70, 14, 82], ⟨15, true, (59617/500000)⟩⟩, ⟨.polynomial 6, [117, 113, 71, 14, 84], ⟨79, true, (55741/500000)⟩⟩, ⟨.polynomial 80, [113, 110, 14, 73, 80], ⟨234, true, (14873/125000)⟩⟩, ⟨.polynomial 8, [113, 11, 112, 67, 83], ⟨126, true, (254327/1000000)⟩⟩, ⟨.polynomial 12, [1, 8, 114, 106, 80], ⟨248, true, (23767/200000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (23767/200000)⟩, ⟨126, true, (254327/1000000)⟩, ⟨234, true, (14873/125000)⟩, ⟨79, true, (55741/500000)⟩, ⟨15, true, (59617/500000)⟩, ⟨28, true, (114033/1000000)⟩, ⟨189, true, (94261/250000)⟩, ⟨169, true, (309759/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [114, 68, 113, 10, 86], ⟨469, true, (254327/1000000)⟩⟩, ⟨.polynomial 81, [22, 99, 5, 103, 68], ⟨59, true, (67213/500000)⟩⟩, ⟨.polynomial 82, [105, 100, 104, 10, 69], ⟨589, true, (36297/250000)⟩⟩, ⟨.polynomial 83, [4, 96, 16, 100, 53], ⟨267, true, (62601/500000)⟩⟩, ⟨.polynomial 84, [14, 97, 3, 101, 54], ⟨467, true, (62601/500000)⟩⟩, ⟨.polynomial 85, [127, 116, 126, 34, 36], ⟨27, true, (37077/250000)⟩⟩, ⟨.polynomial 86, [35, 110, 116, 18, 30], ⟨237, true, (84129/500000)⟩⟩, ⟨.polynomial 87, [127, 101, 125, 66, 27], ⟨568, true, (35493/250000)⟩⟩]
def state18 : List Endpoint := [⟨568, true, (35493/250000)⟩, ⟨237, true, (84129/500000)⟩, ⟨27, true, (37077/250000)⟩, ⟨467, true, (62601/500000)⟩, ⟨267, true, (62601/500000)⟩, ⟨589, true, (36297/250000)⟩, ⟨59, true, (67213/500000)⟩, ⟨469, true, (254327/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨568, true, (35493/250000)⟩, ⟨237, true, (84129/500000)⟩, ⟨27, true, (37077/250000)⟩, ⟨467, true, (62601/500000)⟩, ⟨267, true, (62601/500000)⟩, ⟨589, true, (36297/250000)⟩, ⟨59, true, (67213/500000)⟩, ⟨248, true, (23767/200000)⟩, ⟨126, true, (254327/1000000)⟩, ⟨234, true, (14873/125000)⟩, ⟨79, true, (55741/500000)⟩, ⟨28, true, (114033/1000000)⟩, ⟨189, true, (94261/250000)⟩, ⟨169, true, (309759/1000000)⟩, ⟨148, true, (332957/1000000)⟩, ⟨146, true, (152009/500000)⟩, ⟨378, true, (309759/1000000)⟩, ⟨269, true, (152009/500000)⟩, ⟨259, true, (59747/200000)⟩, ⟨258, true, (68221/200000)⟩, ⟨245, true, (31591/100000)⟩, ⟨239, true, (86653/250000)⟩, ⟨78, true, (145069/500000)⟩, ⟨18, true, (349567/1000000)⟩, ⟨45, true, (323071/1000000)⟩, ⟨39, true, (192947/500000)⟩, ⟨479, false, (47293/125000)⟩, ⟨127, false, (47293/125000)⟩, ⟨247, true, (181267/500000)⟩, ⟨457, false, (285653/1000000)⟩, ⟨137, true, (20033/125000)⟩, ⟨347, false, (120087/200000)⟩, ⟨568, false, (19091/50000)⟩, ⟨268, false, (322861/1000000)⟩, ⟨68, false, (9577/31250)⟩, ⟨789, true, (32057/200000)⟩, ⟨457, true, (137071/1000000)⟩, ⟨469, false, (248679/500000)⟩, ⟨146, false, (483749/1000000)⟩, ⟨368, true, (123759/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨569, true, (3843/25000)⟩, ⟨269, false, (483749/1000000)⟩, ⟨69, false, (610043/1000000)⟩, ⟨578, true, (49679/250000)⟩, ⟨357, false, (122877/250000)⟩, ⟨179, true, (123759/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨39, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 36, 37, 39, 40, 41, 43, 44, 46, 50, 51, 52, 53, 56, 57, 58, 59, 62, 64, 67, 68, 71, 72, 73, 74, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 88, [71, 9, 78, 87, 30, 86, 49], ⟨136, true, (40237/250000)⟩⟩, ⟨.polynomial 89, [69, 86, 36, 87, 68, 8, 50], ⟨689, true, (160927/1000000)⟩⟩, ⟨.polynomial 90, [21, 78, 7, 3, 20, 18, 59], ⟨357, true, (169639/1000000)⟩⟩, ⟨.polynomial 91, [71, 28, 25, 80, 93, 79, 57], ⟨67, true, (10913/100000)⟩⟩, ⟨.polynomial 92, [27, 44, 16, 97, 95, 49, 65], ⟨157, true, (26513/250000)⟩⟩, ⟨.polynomial 93, [81, 13, 87, 4, 26, 76, 46], ⟨237, true, (42711/250000)⟩⟩, ⟨.polynomial 30, [92, 53, 23, 79, 91, 77, 33], ⟨469, true, (275741/1000000)⟩⟩, ⟨.polynomial 30, [93, 54, 24, 80, 92, 78, 44], ⟨127, true, (104879/500000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (104879/500000)⟩, ⟨469, true, (275741/1000000)⟩, ⟨237, true, (42711/250000)⟩, ⟨157, true, (26513/250000)⟩, ⟨67, true, (10913/100000)⟩, ⟨357, true, (169639/1000000)⟩, ⟨689, true, (160927/1000000)⟩, ⟨136, true, (40237/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [100, 75, 13, 4, 14, 76, 69], ⟨567, true, (13247/125000)⟩⟩, ⟨.polynomial 94, [104, 77, 6, 99, 102, 48, 41], ⟨37, true, (8081/40000)⟩⟩, ⟨.polynomial 36, [103, 8, 32, 52, 102, 77, 54], ⟨578, true, (203441/1000000)⟩⟩, ⟨.polynomial 95, [84, 9, 80, 4, 25, 78, 52], ⟨478, true, (172579/1000000)⟩⟩, ⟨.polynomial 96, [99, 79, 27, 94, 98, 59, 38], ⟨126, true, (275741/1000000)⟩⟩, ⟨.polynomial 97, [15, 106, 96], ⟨25, true, (83577/250000)⟩⟩, ⟨.polynomial 40, [107, 76, 3], ⟨78, false, (290027/500000)⟩⟩, ⟨.polynomial 42, [11, 105, 83], ⟨78, true, (29513/100000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (29513/100000)⟩, ⟨78, false, (290027/500000)⟩, ⟨25, true, (83577/250000)⟩, ⟨126, true, (275741/1000000)⟩, ⟨478, true, (172579/1000000)⟩, ⟨578, true, (203441/1000000)⟩, ⟨37, true, (8081/40000)⟩, ⟨567, true, (13247/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 98, [12, 26, 83], ⟨69, true, (78403/250000)⟩⟩, ⟨.polynomial 44, [11, 99, 93], ⟨239, true, (89211/250000)⟩⟩, ⟨.polynomial 50, [22, 100, 85], ⟨269, true, (155601/500000)⟩⟩, ⟨.polynomial 53, [92, 22, 90], ⟨146, true, (155601/500000)⟩⟩, ⟨.polynomial 54, [93, 8, 89], ⟨148, true, (358579/1000000)⟩⟩, ⟨.polynomial 56, [37, 6], ⟨38, true, (134121/1000000)⟩⟩, ⟨.polynomial 57, [35, 65], ⟨129, true, (81641/500000)⟩⟩, ⟨.polynomial 58, [39, 69], ⟨358, true, (40233/250000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (40233/250000)⟩, ⟨129, true, (81641/500000)⟩, ⟨38, true, (134121/1000000)⟩, ⟨148, true, (358579/1000000)⟩, ⟨146, true, (155601/500000)⟩, ⟨269, true, (155601/500000)⟩, ⟨239, true, (89211/250000)⟩, ⟨69, true, (78403/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [37, 62], ⟨149, true, (81641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [89, 101, 35, 15, 117, 1, 30], ⟨578, true, (209139/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [76, 17, 22, 119, 117, 98, 39], ⟨179, true, (64423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [89, 1, 11, 120, 89], ⟨78, false, (143589/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [90, 2, 12, 121, 34, 117], ⟨79, true, (1189/10000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [73, 96, 0, 25, 121, 29, 34], ⟨578, true, (226703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [2, 98, 120, 26, 54, 66, 105], ⟨456, true, (137389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [92, 29, 14, 121, 128, 119, 13], ⟨236, true, (24199/200000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (24199/200000)⟩, ⟨456, true, (137389/1000000)⟩, ⟨578, true, (226703/1000000)⟩, ⟨79, true, (1189/10000)⟩, ⟨78, false, (143589/250000)⟩, ⟨179, true, (64423/500000)⟩, ⟨578, true, (209139/1000000)⟩, ⟨149, true, (81641/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (24199/200000)⟩, ⟨456, true, (137389/1000000)⟩, ⟨578, true, (226703/1000000)⟩, ⟨79, true, (1189/10000)⟩, ⟨179, true, (64423/500000)⟩, ⟨149, true, (81641/500000)⟩, ⟨129, true, (81641/500000)⟩, ⟨38, true, (134121/1000000)⟩, ⟨148, true, (358579/1000000)⟩, ⟨146, true, (155601/500000)⟩, ⟨269, true, (155601/500000)⟩, ⟨239, true, (89211/250000)⟩, ⟨69, true, (78403/250000)⟩, ⟨78, true, (29513/100000)⟩, ⟨25, true, (83577/250000)⟩, ⟨126, true, (275741/1000000)⟩, ⟨127, true, (104879/500000)⟩, ⟨469, true, (275741/1000000)⟩, ⟨157, true, (26513/250000)⟩, ⟨689, true, (160927/1000000)⟩, ⟨136, true, (40237/250000)⟩, ⟨467, true, (62601/500000)⟩, ⟨267, true, (62601/500000)⟩, ⟨59, true, (67213/500000)⟩, ⟨248, true, (23767/200000)⟩, ⟨234, true, (14873/125000)⟩, ⟨28, true, (114033/1000000)⟩, ⟨378, true, (309759/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨245, true, (31591/100000)⟩, ⟨18, true, (349567/1000000)⟩, ⟨247, true, (181267/500000)⟩, ⟨457, false, (285653/1000000)⟩, ⟨347, false, (120087/200000)⟩, ⟨268, false, (322861/1000000)⟩, ⟨68, false, (9577/31250)⟩, ⟨789, true, (32057/200000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 25, 27, 30, 31, 35, 36, 38, 39, 41, 43, 48, 50, 52, 55, 60, 61, 63, 65, 66, 67, 73, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [50, 36, 3, 13, 83, 75, 11], ⟨237, true, (2273/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [50, 10, 16, 74, 55, 53, 79], ⟨69, false, (599703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [51, 11, 17, 75, 51], ⟨126, false, (472293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [52, 12, 18, 76, 51, 9], ⟨269, false, (56871/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 13, 19, 77, 29, 71], ⟨346, true, (57941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 66, 21, 36, 33, 67, 65], ⟨579, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 27, 28, 79, 81, 72, 33], ⟨368, true, (64423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [55, 24, 17, 80, 31, 75], ⟨268, true, (115829/1000000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (115829/1000000)⟩, ⟨368, true, (64423/500000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨346, true, (57941/500000)⟩, ⟨269, false, (56871/125000)⟩, ⟨126, false, (472293/1000000)⟩, ⟨69, false, (599703/1000000)⟩, ⟨237, true, (2273/12500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 25, 18, 81, 57, 13], ⟨146, false, (56871/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [57, 26, 19, 82, 57], ⟨469, false, (472293/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [6, 65, 79, 32, 36, 45, 60], ⟨78, false, (557501/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [7, 66, 80, 33, 45, 57], ⟨278, false, (292081/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 67, 81, 34, 41, 13, 74], ⟨457, true, (73819/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 68, 82, 35, 81, 32], ⟨789, true, (34951/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 70, 6, 36, 43, 1, 77], ⟨456, true, (139321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 34, 25, 7, 97, 45, 93], ⟨16, true, (92047/500000)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (92047/500000)⟩, ⟨456, true, (139321/1000000)⟩, ⟨789, true, (34951/200000)⟩, ⟨457, true, (73819/500000)⟩, ⟨278, false, (292081/500000)⟩, ⟨78, false, (557501/1000000)⟩, ⟨469, false, (472293/1000000)⟩, ⟨146, false, (56871/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [49, 37, 81, 11, 61, 48], ⟨456, false, (357689/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [55, 73, 10, 82, 24, 6], ⟨68, false, (1387/5000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [56, 74, 11, 83, 93, 6], ⟨268, false, (12053/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [57, 75, 12, 84, 52, 85], ⟨346, false, (3103/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [11, 79, 41, 81, 64, 0], ⟨347, false, (116319/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 80, 42, 82, 88, 41], ⟨137, true, (174759/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [13, 81, 43, 83, 63, 5], ⟨457, false, (5407/20000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [60, 78, 27, 82, 7, 35], ⟨67, true, (27901/250000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (27901/250000)⟩, ⟨457, false, (5407/20000)⟩, ⟨137, true, (174759/1000000)⟩, ⟨347, false, (116319/200000)⟩, ⟨346, false, (3103/10000)⟩, ⟨268, false, (12053/40000)⟩, ⟨68, false, (1387/5000)⟩, ⟨456, false, (357689/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [61, 79, 28, 83, 21, 71], ⟨127, false, (9113/25000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [62, 80, 29, 84, 40, 35], ⟨267, true, (26323/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [63, 81, 30, 85, 35, 43], ⟨467, true, (26323/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [64, 82, 31, 86, 70, 17], ⟨479, false, (9113/25000)⟩⟩, ⟨.polynomial 64, [109, 108, 15], ⟨45, true, (166819/500000)⟩⟩, ⟨.polynomial 0, [80, 109, 31], ⟨78, false, (69599/125000)⟩⟩, ⟨.polynomial 65, [14, 107, 88], ⟨18, true, (185047/500000)⟩⟩, ⟨.polynomial 99, [7, 34, 86], ⟨69, true, (20219/62500)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (20219/62500)⟩, ⟨18, true, (185047/500000)⟩, ⟨78, false, (69599/125000)⟩, ⟨45, true, (166819/500000)⟩, ⟨479, false, (9113/25000)⟩, ⟨467, true, (26323/200000)⟩, ⟨267, true, (26323/200000)⟩, ⟨127, false, (9113/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [8, 109, 88], ⟨78, true, (74401/250000)⟩⟩, ⟨.polynomial 67, [32, 102, 97], ⟨239, true, (2299/6250)⟩⟩, ⟨.polynomial 68, [107, 105, 19], ⟨245, true, (325321/1000000)⟩⟩, ⟨.polynomial 70, [105, 104, 29], ⟨259, true, (300829/1000000)⟩⟩, ⟨.polynomial 71, [10, 105, 91], ⟨269, true, (63523/200000)⟩⟩, ⟨.polynomial 100, [57, 30, 95], ⟨138, true, (191397/500000)⟩⟩, ⟨.polynomial 73, [103, 31, 94], ⟨378, true, (157423/500000)⟩⟩, ⟨.polynomial 74, [100, 12, 98], ⟨146, true, (63523/200000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (63523/200000)⟩, ⟨378, true, (157423/500000)⟩, ⟨138, true, (191397/500000)⟩, ⟨269, true, (63523/200000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨245, true, (325321/1000000)⟩, ⟨239, true, (2299/6250)⟩, ⟨78, true, (74401/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨146, true, (63523/200000)⟩, ⟨378, true, (157423/500000)⟩, ⟨138, true, (191397/500000)⟩, ⟨269, true, (63523/200000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨245, true, (325321/1000000)⟩, ⟨239, true, (2299/6250)⟩, ⟨78, true, (74401/250000)⟩, ⟨69, true, (20219/62500)⟩, ⟨18, true, (185047/500000)⟩, ⟨78, false, (69599/125000)⟩, ⟨45, true, (166819/500000)⟩, ⟨479, false, (9113/25000)⟩, ⟨127, false, (9113/25000)⟩, ⟨457, false, (5407/20000)⟩, ⟨137, true, (174759/1000000)⟩, ⟨347, false, (116319/200000)⟩, ⟨268, false, (12053/40000)⟩, ⟨68, false, (1387/5000)⟩, ⟨789, true, (34951/200000)⟩, ⟨457, true, (73819/500000)⟩, ⟨469, false, (472293/1000000)⟩, ⟨146, false, (56871/125000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨269, false, (56871/125000)⟩, ⟨69, false, (599703/1000000)⟩, ⟨236, true, (24199/200000)⟩, ⟨578, true, (226703/1000000)⟩, ⟨179, true, (64423/500000)⟩, ⟨149, true, (81641/500000)⟩, ⟨38, true, (134121/1000000)⟩, ⟨148, true, (358579/1000000)⟩, ⟨25, true, (83577/250000)⟩, ⟨126, true, (275741/1000000)⟩, ⟨469, true, (275741/1000000)⟩, ⟨157, true, (26513/250000)⟩, ⟨59, true, (67213/500000)⟩, ⟨248, true, (23767/200000)⟩, ⟨247, true, (181267/500000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨247, false, (112473/200000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 21, 22, 26, 27, 30, 31, 34, 36, 38, 40, 42, 44, 45, 47, 48, 54, 55, 57, 58, 63, 64, 71, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 76, [35, 27, 59], ⟨158, true, (85151/200000)⟩⟩, ⟨.polynomial 77, [62, 29, 58], ⟨169, true, (157423/500000)⟩⟩, ⟨.polynomial 78, [61, 30, 21], ⟨189, true, (396601/1000000)⟩⟩, ⟨.polynomial 4, [88, 84, 35, 33, 58], ⟨28, true, (15599/125000)⟩⟩, ⟨.polynomial 79, [85, 84, 40, 13, 56], ⟨15, true, (130397/1000000)⟩⟩, ⟨.polynomial 6, [87, 83, 41, 12, 58], ⟨79, true, (119279/1000000)⟩⟩, ⟨.polynomial 80, [83, 80, 12, 43, 54], ⟨234, true, (30877/250000)⟩⟩, ⟨.polynomial 12, [0, 38, 83, 75, 53], ⟨248, true, (31041/250000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (31041/250000)⟩, ⟨234, true, (30877/250000)⟩, ⟨79, true, (119279/1000000)⟩, ⟨15, true, (130397/1000000)⟩, ⟨28, true, (15599/125000)⟩, ⟨189, true, (396601/1000000)⟩, ⟨169, true, (157423/500000)⟩, ⟨158, true, (85151/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 101, [13, 37, 84, 72, 58], ⟨145, true, (839/6250)⟩⟩, ⟨.polynomial 81, [20, 71, 4, 73, 52], ⟨59, true, (14103/100000)⟩⟩, ⟨.polynomial 82, [75, 72, 74, 9, 53], ⟨589, true, (7883/50000)⟩⟩, ⟨.polynomial 83, [44, 68, 14, 72, 50], ⟨267, true, (133053/1000000)⟩⟩, ⟨.polynomial 84, [12, 69, 46, 73, 51], ⟨467, true, (133053/1000000)⟩⟩, ⟨.polynomial 85, [96, 85, 95, 51, 27], ⟨27, true, (156703/1000000)⟩⟩, ⟨.polynomial 87, [95, 72, 93, 41, 24], ⟨568, true, (153783/1000000)⟩⟩, ⟨.polynomial 88, [76, 8, 82, 91, 30, 90, 56], ⟨136, true, (82047/500000)⟩⟩]
def state29 : List Endpoint := [⟨136, true, (82047/500000)⟩, ⟨568, true, (153783/1000000)⟩, ⟨27, true, (156703/1000000)⟩, ⟨467, true, (133053/1000000)⟩, ⟨267, true, (133053/1000000)⟩, ⟨589, true, (7883/50000)⟩, ⟨59, true, (14103/100000)⟩, ⟨145, true, (839/6250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 89, [74, 90, 35, 91, 73, 8, 57], ⟨689, true, (82101/500000)⟩⟩, ⟨.polynomial 102, [48, 43, 19, 92, 85, 50, 63], ⟨268, true, (119373/1000000)⟩⟩, ⟨.polynomial 92, [27, 41, 15, 100, 98, 45, 70], ⟨157, true, (114621/1000000)⟩⟩, ⟨.polynomial 30, [94, 47, 22, 82, 93, 80, 32], ⟨469, true, (58193/200000)⟩⟩, ⟨.polynomial 30, [95, 48, 23, 83, 94, 81, 41], ⟨127, true, (22457/100000)⟩⟩, ⟨.polynomial 31, [78, 30, 15, 81, 29, 80, 65], ⟨67, true, (14419/125000)⟩⟩, ⟨.polynomial 35, [103, 79, 11, 0, 12, 80, 74], ⟨567, true, (109349/1000000)⟩⟩, ⟨.polynomial 95, [86, 6, 82, 3, 54, 80, 62], ⟨478, true, (182473/1000000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (182473/1000000)⟩, ⟨567, true, (109349/1000000)⟩, ⟨67, true, (14419/125000)⟩, ⟨127, true, (22457/100000)⟩, ⟨469, true, (58193/200000)⟩, ⟨157, true, (114621/1000000)⟩, ⟨268, true, (119373/1000000)⟩, ⟨689, true, (82101/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 96, [100, 81, 24, 95, 99, 52, 36], ⟨126, true, (58193/200000)⟩⟩, ⟨.polynomial 97, [11, 107, 97], ⟨25, true, (342703/1000000)⟩⟩, ⟨.polynomial 42, [4, 105, 84], ⟨78, true, (37669/125000)⟩⟩, ⟨.polynomial 98, [5, 21, 84], ⟨69, true, (327631/1000000)⟩⟩, ⟨.polynomial 103, [79, 7, 91], ⟨247, false, (22357/40000)⟩⟩, ⟨.polynomial 50, [17, 100, 86], ⟨269, true, (319053/1000000)⟩⟩, ⟨.polynomial 53, [93, 17, 91], ⟨146, true, (319053/1000000)⟩⟩, ⟨.polynomial 54, [94, 7, 90], ⟨148, true, (368473/1000000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (368473/1000000)⟩, ⟨146, true, (319053/1000000)⟩, ⟨269, true, (319053/1000000)⟩, ⟨247, false, (22357/40000)⟩, ⟨69, true, (327631/1000000)⟩, ⟨78, true, (37669/125000)⟩, ⟨25, true, (342703/1000000)⟩, ⟨126, true, (58193/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [33, 42], ⟨38, true, (143483/1000000)⟩⟩, ⟨.polynomial 57, [31, 57], ⟨129, true, (174821/1000000)⟩⟩, ⟨.polynomial 60, [32, 56], ⟨149, true, (174821/1000000)⟩⟩, ⟨.polynomial 61, [26], ⟨134, false, (5411/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [78, 13, 14, 118, 116, 98, 34], ⟨179, true, (129687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [90, 64, 10, 119, 27, 115], ⟨79, true, (30531/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [63, 95, 0, 16, 119, 23, 27], ⟨578, true, (238303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [49, 97, 118, 17, 50, 59, 104], ⟨456, true, (142319/1000000)⟩⟩]
def state32 : List Endpoint := [⟨456, true, (142319/1000000)⟩, ⟨578, true, (238303/1000000)⟩, ⟨79, true, (30531/250000)⟩, ⟨179, true, (129687/1000000)⟩, ⟨134, false, (5411/6250)⟩, ⟨149, true, (174821/1000000)⟩, ⟨129, true, (174821/1000000)⟩, ⟨38, true, (143483/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨456, true, (142319/1000000)⟩, ⟨578, true, (238303/1000000)⟩, ⟨79, true, (30531/250000)⟩, ⟨179, true, (129687/1000000)⟩, ⟨134, false, (5411/6250)⟩, ⟨149, true, (174821/1000000)⟩, ⟨129, true, (174821/1000000)⟩, ⟨38, true, (143483/1000000)⟩, ⟨148, true, (368473/1000000)⟩, ⟨146, true, (319053/1000000)⟩, ⟨269, true, (319053/1000000)⟩, ⟨247, false, (22357/40000)⟩, ⟨69, true, (327631/1000000)⟩, ⟨78, true, (37669/125000)⟩, ⟨25, true, (342703/1000000)⟩, ⟨126, true, (58193/200000)⟩, ⟨127, true, (22457/100000)⟩, ⟨469, true, (58193/200000)⟩, ⟨157, true, (114621/1000000)⟩, ⟨268, true, (119373/1000000)⟩, ⟨689, true, (82101/500000)⟩, ⟨136, true, (82047/500000)⟩, ⟨467, true, (133053/1000000)⟩, ⟨267, true, (133053/1000000)⟩, ⟨59, true, (14103/100000)⟩, ⟨248, true, (31041/250000)⟩, ⟨234, true, (30877/250000)⟩, ⟨28, true, (15599/125000)⟩, ⟨378, true, (157423/500000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨245, true, (325321/1000000)⟩, ⟨239, true, (2299/6250)⟩, ⟨18, true, (185047/500000)⟩, ⟨457, false, (5407/20000)⟩, ⟨347, false, (116319/200000)⟩, ⟨268, false, (12053/40000)⟩, ⟨68, false, (1387/5000)⟩, ⟨789, true, (34951/200000)⟩, ⟨247, true, (181267/500000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 33, 36, 41, 44, 45, 46, 49, 54, 56, 57, 58, 59, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 20, 12, 75, 81, 73, 31], ⟨236, true, (122161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [51, 38, 3, 14, 82, 74, 32], ⟨237, true, (93747/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [51, 11, 17, 74, 56, 54, 78], ⟨69, false, (37279/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [52, 12, 18, 75, 52], ⟨126, false, (232221/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [53, 13, 19, 76, 52, 10], ⟨269, false, (111473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 14, 20, 77, 31, 72], ⟨346, true, (59297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 67, 22, 44, 35, 68, 66], ⟨579, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 29, 30, 79, 80, 73, 35], ⟨368, true, (129913/1000000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (129913/1000000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨346, true, (59297/500000)⟩, ⟨269, false, (111473/250000)⟩, ⟨126, false, (232221/500000)⟩, ⟨69, false, (37279/62500)⟩, ⟨237, true, (93747/500000)⟩, ⟨236, true, (122161/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 25, 18, 80, 57, 13], ⟨146, false, (111473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [57, 26, 19, 81, 57], ⟨469, false, (232221/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [5, 65, 79, 33, 37, 46, 60], ⟨78, false, (271351/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 66, 80, 34, 46, 57], ⟨278, false, (14343/25000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 67, 81, 35, 42, 12, 74], ⟨457, true, (151741/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 68, 82, 36, 81, 33], ⟨789, true, (35799/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 70, 33, 37, 44, 1, 77], ⟨456, true, (142881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [61, 35, 25, 34, 95, 47, 91], ⟨16, true, (38773/200000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (38773/200000)⟩, ⟨456, true, (142881/1000000)⟩, ⟨789, true, (35799/200000)⟩, ⟨457, true, (151741/1000000)⟩, ⟨278, false, (14343/25000)⟩, ⟨78, false, (271351/500000)⟩, ⟨469, false, (232221/500000)⟩, ⟨146, false, (111473/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [50, 38, 81, 10, 61, 49], ⟨456, false, (70059/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [57, 73, 9, 82, 24, 6], ⟨68, false, (267139/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [58, 74, 10, 83, 52, 84], ⟨346, false, (299909/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [10, 78, 41, 80, 23, 0], ⟨347, false, (8862/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [11, 79, 42, 81, 87, 41], ⟨137, true, (178973/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [12, 80, 43, 82, 63, 4], ⟨457, false, (264017/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [61, 77, 25, 81, 6, 34], ⟨67, true, (116939/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [62, 78, 26, 82, 19, 70], ⟨127, false, (36019/100000)⟩⟩]
def state35 : List Endpoint := [⟨127, false, (36019/100000)⟩, ⟨67, true, (116939/1000000)⟩, ⟨457, false, (264017/1000000)⟩, ⟨137, true, (178973/1000000)⟩, ⟨347, false, (8862/15625)⟩, ⟨346, false, (299909/1000000)⟩, ⟨68, false, (267139/1000000)⟩, ⟨456, false, (70059/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [63, 79, 27, 83, 39, 34], ⟨267, true, (136789/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [64, 80, 28, 84, 34, 42], ⟨467, true, (136789/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [65, 81, 29, 85, 70, 16], ⟨479, false, (36019/100000)⟩⟩, ⟨.polynomial 64, [106, 105, 14], ⟨45, true, (337741/1000000)⟩⟩, ⟨.polynomial 65, [12, 103, 86], ⟨18, true, (75973/200000)⟩⟩, ⟨.polynomial 99, [6, 31, 84], ⟨69, true, (332063/1000000)⟩⟩, ⟨.polynomial 66, [7, 105, 86], ⟨78, true, (302939/1000000)⟩⟩, ⟨.polynomial 67, [29, 100, 95], ⟨239, true, (186747/500000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (186747/500000)⟩, ⟨78, true, (302939/1000000)⟩, ⟨69, true, (332063/1000000)⟩, ⟨18, true, (75973/200000)⟩, ⟨45, true, (337741/1000000)⟩, ⟨479, false, (36019/100000)⟩, ⟨467, true, (136789/1000000)⟩, ⟨267, true, (136789/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 68, [104, 103, 17], ⟨245, true, (328881/1000000)⟩⟩, ⟨.polynomial 2, [105, 48, 42], ⟨124, true, (351509/500000)⟩⟩, ⟨.polynomial 104, [106, 9, 8], ⟨247, true, (183289/500000)⟩⟩, ⟨.polynomial 3, [107, 45, 52], ⟨249, true, (351509/500000)⟩⟩, ⟨.polynomial 70, [106, 105, 29], ⟨259, true, (301051/1000000)⟩⟩, ⟨.polynomial 71, [12, 106, 92], ⟨269, true, (322789/1000000)⟩⟩, ⟨.polynomial 100, [59, 30, 96], ⟨138, true, (387007/1000000)⟩⟩, ⟨.polynomial 73, [104, 31, 95], ⟨378, true, (315913/1000000)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (315913/1000000)⟩, ⟨138, true, (387007/1000000)⟩, ⟨269, true, (322789/1000000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨249, true, (351509/500000)⟩, ⟨247, true, (183289/500000)⟩, ⟨124, true, (351509/500000)⟩, ⟨245, true, (328881/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨378, true, (315913/1000000)⟩, ⟨138, true, (387007/1000000)⟩, ⟨269, true, (322789/1000000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨249, true, (351509/500000)⟩, ⟨247, true, (183289/500000)⟩, ⟨124, true, (351509/500000)⟩, ⟨245, true, (328881/1000000)⟩, ⟨239, true, (186747/500000)⟩, ⟨78, true, (302939/1000000)⟩, ⟨69, true, (332063/1000000)⟩, ⟨18, true, (75973/200000)⟩, ⟨45, true, (337741/1000000)⟩, ⟨479, false, (36019/100000)⟩, ⟨467, true, (136789/1000000)⟩, ⟨127, false, (36019/100000)⟩, ⟨457, false, (264017/1000000)⟩, ⟨137, true, (178973/1000000)⟩, ⟨347, false, (8862/15625)⟩, ⟨68, false, (267139/1000000)⟩, ⟨789, true, (35799/200000)⟩, ⟨457, true, (151741/1000000)⟩, ⟨78, false, (271351/500000)⟩, ⟨469, false, (232221/500000)⟩, ⟨146, false, (111473/250000)⟩, ⟨579, true, (115051/1000000)⟩, ⟨269, false, (111473/250000)⟩, ⟨126, false, (232221/500000)⟩, ⟨69, false, (37279/62500)⟩, ⟨236, true, (122161/1000000)⟩, ⟨578, true, (238303/1000000)⟩, ⟨179, true, (129687/1000000)⟩, ⟨134, false, (5411/6250)⟩, ⟨149, true, (174821/1000000)⟩, ⟨38, true, (143483/1000000)⟩, ⟨148, true, (368473/1000000)⟩, ⟨247, false, (22357/40000)⟩, ⟨25, true, (342703/1000000)⟩, ⟨126, true, (58193/200000)⟩, ⟨469, true, (58193/200000)⟩, ⟨157, true, (114621/1000000)⟩, ⟨59, true, (14103/100000)⟩, ⟨248, true, (31041/250000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (6579854846901/10040000000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 26, 27, 29, 30, 31, 33, 35, 36, 37, 39, 41, 43, 44, 45, 47, 48, 51, 54, 55, 57, 58, 64, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 74, [65, 14, 63], ⟨146, true, (322789/1000000)⟩⟩, ⟨.polynomial 76, [41, 31, 62], ⟨158, true, (111481/250000)⟩⟩, ⟨.polynomial 77, [65, 33, 61], ⟨169, true, (315687/1000000)⟩⟩, ⟨.polynomial 78, [64, 34, 23], ⟨189, true, (200841/500000)⟩⟩, ⟨.polynomial 4, [89, 85, 41, 38, 61], ⟨28, true, (129737/1000000)⟩⟩, ⟨.polynomial 79, [86, 85, 46, 16, 59], ⟨15, true, (134757/1000000)⟩⟩, ⟨.polynomial 6, [88, 84, 47, 15, 61], ⟨79, true, (6119/50000)⟩⟩, ⟨.polynomial 80, [84, 11, 15, 49, 57], ⟨234, true, (63751/500000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (63751/500000)⟩, ⟨79, true, (6119/50000)⟩, ⟨15, true, (134757/1000000)⟩, ⟨28, true, (129737/1000000)⟩, ⟨189, true, (200841/500000)⟩, ⟨169, true, (315687/1000000)⟩, ⟨158, true, (111481/250000)⟩, ⟨146, true, (322789/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [0, 43, 14, 78, 40], ⟨248, true, (129783/1000000)⟩⟩, ⟨.polynomial 101, [16, 42, 15, 75, 61], ⟨145, true, (14019/100000)⟩⟩, ⟨.polynomial 81, [22, 74, 4, 76, 56], ⟨59, true, (71801/500000)⟩⟩, ⟨.polynomial 82, [78, 75, 77, 9, 57], ⟨589, true, (16379/100000)⟩⟩, ⟨.polynomial 83, [50, 71, 14, 75, 55], ⟨267, true, (137627/1000000)⟩⟩, ⟨.polynomial 84, [12, 72, 52, 76, 56], ⟨467, true, (137627/1000000)⟩⟩, ⟨.polynomial 85, [97, 88, 96, 19, 30], ⟨27, true, (80943/500000)⟩⟩, ⟨.polynomial 87, [96, 75, 94, 45, 37], ⟨568, true, (159763/1000000)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (159763/1000000)⟩, ⟨27, true, (80943/500000)⟩, ⟨467, true, (137627/1000000)⟩, ⟨267, true, (137627/1000000)⟩, ⟨589, true, (16379/100000)⟩, ⟨59, true, (71801/500000)⟩, ⟨145, true, (14019/100000)⟩, ⟨248, true, (129783/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 88, [79, 8, 85, 22, 33, 92, 52], ⟨136, true, (16797/100000)⟩⟩, ⟨.polynomial 89, [77, 21, 37, 93, 76, 8, 53], ⟨689, true, (168353/1000000)⟩⟩, ⟨.polynomial 102, [53, 47, 19, 94, 88, 56, 50], ⟨268, true, (6241/50000)⟩⟩, ⟨.polynomial 92, [30, 44, 15, 101, 99, 49, 73], ⟨157, true, (117767/1000000)⟩⟩, ⟨.polynomial 30, [96, 51, 22, 85, 24, 83, 35], ⟨469, true, (59669/200000)⟩⟩, ⟨.polynomial 30, [97, 52, 23, 86, 25, 84, 44], ⟨127, true, (14461/62500)⟩⟩, ⟨.polynomial 31, [81, 33, 15, 84, 32, 83, 69], ⟨67, true, (118393/1000000)⟩⟩, ⟨.polynomial 35, [104, 82, 11, 0, 12, 83, 77], ⟨567, true, (110997/1000000)⟩⟩]
def state40 : List Endpoint := [⟨567, true, (110997/1000000)⟩, ⟨67, true, (118393/1000000)⟩, ⟨127, true, (14461/62500)⟩, ⟨469, true, (59669/200000)⟩, ⟨157, true, (117767/1000000)⟩, ⟨268, true, (6241/50000)⟩, ⟨689, true, (168353/1000000)⟩, ⟨136, true, (16797/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 95, [89, 6, 85, 3, 59, 83, 67], ⟨478, true, (187277/1000000)⟩⟩, ⟨.polynomial 96, [31, 84, 24, 98, 101, 56, 38], ⟨126, true, (59669/200000)⟩⟩, ⟨.polynomial 96, [32, 85, 25, 99, 102, 57, 53], ⟨479, true, (14461/62500)⟩⟩, ⟨.polynomial 97, [12, 109, 101], ⟨25, true, (173943/500000)⟩⟩, ⟨.polynomial 42, [5, 107, 88], ⟨78, true, (304393/1000000)⟩⟩, ⟨.polynomial 98, [6, 22, 88], ⟨69, true, (333773/1000000)⟩⟩, ⟨.polynomial 103, [83, 8, 95], ⟨247, false, (552119/1000000)⟩⟩, ⟨.polynomial 47, [107, 18, 17], ⟨247, true, (184127/500000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (184127/500000)⟩, ⟨247, false, (552119/1000000)⟩, ⟨69, true, (333773/1000000)⟩, ⟨78, true, (304393/1000000)⟩, ⟨25, true, (173943/500000)⟩, ⟨479, true, (14461/62500)⟩, ⟨126, true, (59669/200000)⟩, ⟨478, true, (187277/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨247, true, (184127/500000)⟩, ⟨247, false, (552119/1000000)⟩, ⟨69, true, (333773/1000000)⟩, ⟨78, true, (304393/1000000)⟩, ⟨25, true, (173943/500000)⟩, ⟨479, true, (14461/62500)⟩, ⟨126, true, (59669/200000)⟩, ⟨478, true, (187277/1000000)⟩, ⟨567, true, (110997/1000000)⟩, ⟨67, true, (118393/1000000)⟩, ⟨127, true, (14461/62500)⟩, ⟨469, true, (59669/200000)⟩, ⟨157, true, (117767/1000000)⟩, ⟨268, true, (6241/50000)⟩, ⟨689, true, (168353/1000000)⟩, ⟨136, true, (16797/100000)⟩, ⟨568, true, (159763/1000000)⟩, ⟨467, true, (137627/1000000)⟩, ⟨267, true, (137627/1000000)⟩, ⟨589, true, (16379/100000)⟩, ⟨59, true, (71801/500000)⟩, ⟨145, true, (14019/100000)⟩, ⟨248, true, (129783/1000000)⟩, ⟨234, true, (63751/500000)⟩, ⟨28, true, (129737/1000000)⟩, ⟨169, true, (315687/1000000)⟩, ⟨378, true, (315913/1000000)⟩, ⟨259, true, (301051/1000000)⟩, ⟨245, true, (328881/1000000)⟩, ⟨239, true, (186747/500000)⟩, ⟨18, true, (75973/200000)⟩, ⟨45, true, (337741/1000000)⟩, ⟨457, false, (264017/1000000)⟩, ⟨347, false, (8862/15625)⟩, ⟨68, false, (267139/1000000)⟩, ⟨789, true, (35799/200000)⟩, ⟨457, true, (151741/1000000)⟩, ⟨78, false, (271351/500000)⟩, ⟨146, false, (111473/250000)⟩, ⟨269, false, (111473/250000)⟩, ⟨69, false, (37279/62500)⟩, ⟨578, true, (238303/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (92793/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 29, 32, 35, 39, 40, 43, 44, 48, 50, 51, 52, 53, 54, 56, 58, 60, 62, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 50, [18, 71, 57], ⟨269, true, (323627/1000000)⟩⟩, ⟨.polynomial 53, [64, 18, 62], ⟨146, true, (323627/1000000)⟩⟩, ⟨.polynomial 54, [65, 9, 61], ⟨148, true, (373277/1000000)⟩⟩, ⟨.polynomial 56, [29, 40], ⟨38, true, (927/6250)⟩⟩, ⟨.polynomial 57, [29, 43], ⟨129, true, (178089/1000000)⟩⟩, ⟨.polynomial 60, [30, 43], ⟨149, true, (178089/1000000)⟩⟩, ⟨.polynomial 61, [27], ⟨134, false, (85981/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [51, 15, 16, 87, 85, 69, 32], ⟨179, true, (64913/500000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (64913/500000)⟩, ⟨134, false, (85981/100000)⟩, ⟨149, true, (178089/1000000)⟩, ⟨129, true, (178089/1000000)⟩, ⟨38, true, (927/6250)⟩, ⟨148, true, (373277/1000000)⟩, ⟨146, true, (323627/1000000)⟩, ⟨269, true, (323627/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [61, 49, 11, 88, 28, 84], ⟨79, true, (123507/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [49, 66, 0, 18, 88, 25, 28], ⟨578, true, (243859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [47, 68, 87, 19, 41, 46, 75], ⟨456, true, (72503/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 25, 13, 88, 94, 86, 40], ⟨236, true, (122761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 47, 3, 15, 95, 87, 41], ⟨237, true, (190411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [64, 11, 19, 87, 69, 67, 91], ⟨69, false, (594577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [65, 12, 20, 88, 65], ⟨126, false, (114967/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 13, 21, 89, 65, 10], ⟨269, false, (440971/1000000)⟩⟩]
def state43 : List Endpoint := [⟨269, false, (440971/1000000)⟩, ⟨126, false, (114967/250000)⟩, ⟨69, false, (594577/1000000)⟩, ⟨237, true, (190411/1000000)⟩, ⟨236, true, (122761/1000000)⟩, ⟨456, true, (72503/500000)⟩, ⟨578, true, (243859/1000000)⟩, ⟨79, true, (123507/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 14, 22, 90, 39, 85], ⟨346, true, (120713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [68, 80, 27, 17, 44, 81, 79], ⟨579, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 35, 36, 92, 93, 86, 44], ⟨368, true, (130547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [69, 30, 18, 93, 70, 13], ⟨146, false, (440971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [70, 31, 19, 94, 70], ⟨469, false, (114967/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [5, 78, 92, 39, 45, 55, 73], ⟨78, false, (53577/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 79, 93, 40, 50, 11, 86], ⟨457, true, (76857/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 80, 94, 41, 93, 37], ⟨789, true, (45467/250000)⟩⟩]
def state44 : List Endpoint := [⟨789, true, (45467/250000)⟩, ⟨457, true, (76857/500000)⟩, ⟨78, false, (53577/100000)⟩, ⟨469, false, (114967/250000)⟩, ⟨146, false, (440971/1000000)⟩, ⟨368, true, (130547/1000000)⟩, ⟨579, true, (4603/40000)⟩, ⟨346, true, (120713/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 38, 23, 37, 106, 54, 102], ⟨16, true, (99459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [58, 42, 92, 8, 72, 57], ⟨456, false, (86333/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [69, 84, 7, 93, 22, 4], ⟨68, false, (262231/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [70, 85, 8, 94, 60, 95], ⟨346, false, (291953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [8, 89, 45, 91, 102, 13], ⟨267, false, (61571/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [9, 90, 46, 92, 22, 1], ⟨347, false, (279359/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 91, 47, 93, 99, 45], ⟨137, true, (181787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [11, 92, 48, 94, 76, 5], ⟨457, false, (260227/1000000)⟩⟩]
def state45 : List Endpoint := [⟨457, false, (260227/1000000)⟩, ⟨137, true, (181787/1000000)⟩, ⟨347, false, (279359/500000)⟩, ⟨267, false, (61571/250000)⟩, ⟨346, false, (291953/1000000)⟩, ⟨68, false, (262231/1000000)⟩, ⟨456, false, (86333/250000)⟩, ⟨16, true, (99459/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨457, false, (260227/1000000)⟩, ⟨137, true, (181787/1000000)⟩, ⟨347, false, (279359/500000)⟩, ⟨267, false, (61571/250000)⟩, ⟨68, false, (262231/1000000)⟩, ⟨16, true, (99459/500000)⟩, ⟨789, true, (45467/250000)⟩, ⟨457, true, (76857/500000)⟩, ⟨78, false, (53577/100000)⟩, ⟨469, false, (114967/250000)⟩, ⟨146, false, (440971/1000000)⟩, ⟨368, true, (130547/1000000)⟩, ⟨579, true, (4603/40000)⟩, ⟨269, false, (440971/1000000)⟩, ⟨126, false, (114967/250000)⟩, ⟨69, false, (594577/1000000)⟩, ⟨237, true, (190411/1000000)⟩, ⟨236, true, (122761/1000000)⟩, ⟨456, true, (72503/500000)⟩, ⟨578, true, (243859/1000000)⟩, ⟨79, true, (123507/1000000)⟩, ⟨179, true, (64913/500000)⟩, ⟨134, false, (85981/100000)⟩, ⟨149, true, (178089/1000000)⟩, ⟨38, true, (927/6250)⟩, ⟨148, true, (373277/1000000)⟩, ⟨146, true, (323627/1000000)⟩, ⟨269, true, (323627/1000000)⟩, ⟨247, false, (552119/1000000)⟩, ⟨69, true, (333773/1000000)⟩, ⟨25, true, (173943/500000)⟩, ⟨479, true, (14461/62500)⟩, ⟨126, true, (59669/200000)⟩, ⟨469, true, (59669/200000)⟩, ⟨157, true, (117767/1000000)⟩, ⟨268, true, (6241/50000)⟩, ⟨136, true, (16797/100000)⟩, ⟨59, true, (71801/500000)⟩, ⟨248, true, (129783/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 43, 44, 45, 47, 52, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [39, 52, 21, 56, 5, 29], ⟨67, true, (119449/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [40, 53, 22, 57, 15, 47], ⟨127, false, (89661/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [41, 54, 23, 58, 34, 29], ⟨267, true, (13947/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [42, 55, 24, 59, 29, 36], ⟨467, true, (13947/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [43, 56, 25, 60, 47, 13], ⟨479, false, (89661/250000)⟩⟩, ⟨.polynomial 64, [81, 80, 12], ⟨45, true, (169857/500000)⟩⟩, ⟨.polynomial 65, [11, 78, 61], ⟨18, true, (192459/500000)⟩⟩, ⟨.polynomial 99, [6, 27, 59], ⟨69, true, (83989/250000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (83989/250000)⟩, ⟨18, true, (192459/500000)⟩, ⟨45, true, (169857/500000)⟩, ⟨479, false, (89661/250000)⟩, ⟨467, true, (13947/100000)⟩, ⟨267, true, (13947/100000)⟩, ⟨127, false, (89661/250000)⟩, ⟨67, true, (119449/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 67, [24, 74, 69], ⟨239, true, (376411/1000000)⟩⟩, ⟨.polynomial 68, [78, 77, 27], ⟨245, true, (165503/500000)⟩⟩, ⟨.polynomial 2, [79, 42, 36], ⟨124, true, (178743/250000)⟩⟩, ⟨.polynomial 104, [80, 8, 7], ⟨247, true, (18597/50000)⟩⟩, ⟨.polynomial 3, [81, 39, 45], ⟨249, true, (178743/250000)⟩⟩, ⟨.polynomial 70, [80, 79, 25], ⟨259, true, (12043/40000)⟩⟩, ⟨.polynomial 71, [11, 80, 66], ⟨269, true, (32547/100000)⟩⟩, ⟨.polynomial 100, [51, 26, 70], ⟨138, true, (391517/1000000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (391517/1000000)⟩, ⟨269, true, (32547/100000)⟩, ⟨259, true, (12043/40000)⟩, ⟨249, true, (178743/250000)⟩, ⟨247, true, (18597/50000)⟩, ⟨124, true, (178743/250000)⟩, ⟨245, true, (165503/500000)⟩, ⟨239, true, (376411/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [78, 27, 69], ⟨378, true, (316547/1000000)⟩⟩, ⟨.polynomial 74, [75, 13, 73], ⟨146, true, (32547/100000)⟩⟩, ⟨.polynomial 76, [52, 37, 72], ⟨158, true, (227313/500000)⟩⟩, ⟨.polynomial 77, [75, 40, 71], ⟨169, true, (157913/500000)⟩⟩, ⟨.polynomial 78, [74, 41, 26], ⟨189, true, (202347/500000)⟩⟩, ⟨.polynomial 4, [99, 95, 51, 45, 72], ⟨28, true, (26501/200000)⟩⟩, ⟨.polynomial 79, [96, 95, 59, 15, 71], ⟨15, true, (1367/10000)⟩⟩, ⟨.polynomial 80, [93, 10, 14, 61, 68], ⟨234, true, (131597/1000000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (131597/1000000)⟩, ⟨15, true, (1367/10000)⟩, ⟨28, true, (26501/200000)⟩, ⟨189, true, (202347/500000)⟩, ⟨169, true, (157913/500000)⟩, ⟨158, true, (227313/500000)⟩, ⟨146, true, (32547/100000)⟩, ⟨378, true, (316547/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 12, [0, 49, 13, 87, 46], ⟨248, true, (26893/200000)⟩⟩, ⟨.polynomial 101, [15, 48, 14, 84, 72], ⟨145, true, (35779/250000)⟩⟩, ⟨.polynomial 81, [20, 83, 3, 85, 68], ⟨59, true, (18099/125000)⟩⟩, ⟨.polynomial 82, [87, 84, 86, 8, 69], ⟨589, true, (33287/200000)⟩⟩, ⟨.polynomial 105, [33, 80, 20, 84, 67], ⟨67, true, (119939/1000000)⟩⟩, ⟨.polynomial 83, [61, 81, 14, 85, 68], ⟨267, true, (139883/1000000)⟩⟩, ⟨.polynomial 106, [65, 82, 15, 83, 33], ⟨689, true, (34007/200000)⟩⟩, ⟨.polynomial 84, [13, 83, 64, 87, 70], ⟨467, true, (139883/1000000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (139883/1000000)⟩, ⟨689, true, (34007/200000)⟩, ⟨267, true, (139883/1000000)⟩, ⟨67, true, (119939/1000000)⟩, ⟨589, true, (33287/200000)⟩, ⟨59, true, (18099/125000)⟩, ⟨145, true, (35779/250000)⟩, ⟨248, true, (26893/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [108, 99, 107, 20, 32], ⟨27, true, (2077/12500)⟩⟩, ⟨.polynomial 107, [109, 45, 108, 64, 33], ⟨79, true, (61907/500000)⟩⟩, ⟨.polynomial 87, [108, 87, 106, 53, 42], ⟨568, true, (32559/200000)⟩⟩, ⟨.polynomial 108, [101, 4, 100, 87, 48], ⟨789, true, (182223/1000000)⟩⟩, ⟨.polynomial 88, [92, 12, 98, 25, 37, 105, 64], ⟨136, true, (86609/500000)⟩⟩, ⟨.polynomial 89, [90, 24, 1, 106, 89, 12, 65], ⟨689, true, (86887/500000)⟩⟩, ⟨.polynomial 102, [63, 55, 22, 107, 101, 70, 60], ⟨268, true, (127913/1000000)⟩⟩, ⟨.polynomial 92, [32, 51, 18, 114, 112, 58, 88], ⟨157, true, (2387/20000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (2387/20000)⟩, ⟨268, true, (127913/1000000)⟩, ⟨689, true, (86887/500000)⟩, ⟨136, true, (86609/500000)⟩, ⟨789, true, (182223/1000000)⟩, ⟨568, true, (32559/200000)⟩, ⟨79, true, (61907/500000)⟩, ⟨27, true, (2077/12500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, true, (2387/20000)⟩, ⟨268, true, (127913/1000000)⟩, ⟨689, true, (86887/500000)⟩, ⟨136, true, (86609/500000)⟩, ⟨789, true, (182223/1000000)⟩, ⟨568, true, (32559/200000)⟩, ⟨79, true, (61907/500000)⟩, ⟨27, true, (2077/12500)⟩, ⟨467, true, (139883/1000000)⟩, ⟨267, true, (139883/1000000)⟩, ⟨67, true, (119939/1000000)⟩, ⟨589, true, (33287/200000)⟩, ⟨59, true, (18099/125000)⟩, ⟨145, true, (35779/250000)⟩, ⟨248, true, (26893/200000)⟩, ⟨234, true, (131597/1000000)⟩, ⟨28, true, (26501/200000)⟩, ⟨169, true, (157913/500000)⟩, ⟨146, true, (32547/100000)⟩, ⟨378, true, (316547/1000000)⟩, ⟨269, true, (32547/100000)⟩, ⟨259, true, (12043/40000)⟩, ⟨249, true, (178743/250000)⟩, ⟨124, true, (178743/250000)⟩, ⟨245, true, (165503/500000)⟩, ⟨239, true, (376411/1000000)⟩, ⟨18, true, (192459/500000)⟩, ⟨45, true, (169857/500000)⟩, ⟨479, false, (89661/250000)⟩, ⟨127, false, (89661/250000)⟩, ⟨457, false, (260227/1000000)⟩, ⟨347, false, (279359/500000)⟩, ⟨68, false, (262231/1000000)⟩, ⟨457, true, (76857/500000)⟩, ⟨78, false, (53577/100000)⟩, ⟨469, false, (114967/250000)⟩, ⟨146, false, (440971/1000000)⟩, ⟨269, false, (440971/1000000)⟩, ⟨126, false, (114967/250000)⟩, ⟨69, false, (594577/1000000)⟩, ⟨578, true, (243859/1000000)⟩, ⟨179, true, (64913/500000)⟩, ⟨148, true, (373277/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 38, 40, 42, 44, 47, 48, 49, 50, 53, 54, 55, 59, 61, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 30, [73, 41, 20, 62, 22, 60, 29], ⟨469, true, (151731/500000)⟩⟩, ⟨.polynomial 30, [74, 42, 21, 63, 23, 61, 36], ⟨127, true, (47333/200000)⟩⟩, ⟨.polynomial 35, [80, 58, 13, 12, 14, 59, 55], ⟨567, true, (55887/500000)⟩⟩, ⟨.polynomial 95, [65, 5, 61, 2, 45, 59, 46], ⟨478, true, (190717/1000000)⟩⟩, ⟨.polynomial 96, [27, 60, 22, 74, 77, 45, 32], ⟨126, true, (151731/500000)⟩⟩, ⟨.polynomial 96, [28, 61, 23, 75, 78, 46, 43], ⟨479, true, (47333/200000)⟩⟩, ⟨.polynomial 97, [13, 85, 77], ⟨25, true, (2201/6250)⟩⟩, ⟨.polynomial 42, [17, 83, 64], ⟨78, true, (305939/1000000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (305939/1000000)⟩, ⟨25, true, (2201/6250)⟩, ⟨479, true, (47333/200000)⟩, ⟨126, true, (151731/500000)⟩, ⟨478, true, (190717/1000000)⟩, ⟨567, true, (55887/500000)⟩, ⟨127, true, (47333/200000)⟩, ⟨469, true, (151731/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 98, [18, 14, 64], ⟨69, true, (336753/1000000)⟩⟩, ⟨.polynomial 103, [61, 7, 71], ⟨247, false, (54683/100000)⟩⟩, ⟨.polynomial 47, [83, 19, 18], ⟨247, true, (186383/500000)⟩⟩, ⟨.polynomial 50, [20, 81, 67], ⟨269, true, (325883/1000000)⟩⟩, ⟨.polynomial 53, [74, 20, 72], ⟨146, true, (325883/1000000)⟩⟩, ⟨.polynomial 54, [75, 9, 71], ⟨148, true, (376717/1000000)⟩⟩, ⟨.polynomial 56, [33, 48], ⟨38, true, (150763/1000000)⟩⟩, ⟨.polynomial 57, [32, 52], ⟨129, true, (179687/1000000)⟩⟩]
def state52 : List Endpoint := [⟨129, true, (179687/1000000)⟩, ⟨38, true, (150763/1000000)⟩, ⟨148, true, (376717/1000000)⟩, ⟨146, true, (325883/1000000)⟩, ⟨269, true, (325883/1000000)⟩, ⟨247, true, (186383/500000)⟩, ⟨247, false, (54683/100000)⟩, ⟨69, true, (336753/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 60, [33, 52], ⟨149, true, (179687/1000000)⟩⟩, ⟨.polynomial 61, [30], ⟨134, false, (214221/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 15, 28, 97, 95, 79, 35], ⟨179, true, (129849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [73, 59, 11, 98, 31, 94], ⟨79, true, (4967/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [59, 76, 0, 30, 98, 25, 31], ⟨578, true, (246617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [55, 78, 97, 31, 48, 54, 85], ⟨456, true, (146363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 24, 13, 98, 104, 96, 47], ⟨236, true, (123071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [76, 27, 3, 15, 105, 97, 48], ⟨237, true, (47981/250000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (47981/250000)⟩, ⟨236, true, (123071/1000000)⟩, ⟨456, true, (146363/1000000)⟩, ⟨578, true, (246617/1000000)⟩, ⟨79, true, (4967/40000)⟩, ⟨179, true, (129849/1000000)⟩, ⟨134, false, (214221/250000)⟩, ⟨149, true, (179687/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [76, 11, 19, 97, 76], ⟨126, false, (114403/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 12, 20, 98, 76, 9], ⟨269, false, (219273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [78, 13, 21, 99, 41, 94], ⟨346, true, (30641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [79, 89, 25, 16, 48, 90, 88], ⟨579, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 36, 37, 101, 102, 95, 47], ⟨368, true, (65509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [80, 28, 17, 102, 81, 12], ⟨146, false, (219273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [81, 29, 18, 103, 81], ⟨469, false, (114403/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [5, 87, 101, 40, 47, 63, 84], ⟨78, false, (266129/500000)⟩⟩]
def state54 : List Endpoint := [⟨78, false, (266129/500000)⟩, ⟨469, false, (114403/250000)⟩, ⟨146, false, (219273/500000)⟩, ⟨368, true, (65509/500000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨346, true, (30641/250000)⟩, ⟨269, false, (219273/500000)⟩, ⟨126, false, (114403/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨78, false, (266129/500000)⟩, ⟨469, false, (114403/250000)⟩, ⟨146, false, (219273/500000)⟩, ⟨368, true, (65509/500000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨346, true, (30641/250000)⟩, ⟨269, false, (219273/500000)⟩, ⟨126, false, (114403/250000)⟩, ⟨237, true, (47981/250000)⟩, ⟨236, true, (123071/1000000)⟩, ⟨456, true, (146363/1000000)⟩, ⟨578, true, (246617/1000000)⟩, ⟨79, true, (4967/40000)⟩, ⟨179, true, (129849/1000000)⟩, ⟨134, false, (214221/250000)⟩, ⟨149, true, (179687/1000000)⟩, ⟨38, true, (150763/1000000)⟩, ⟨148, true, (376717/1000000)⟩, ⟨146, true, (325883/1000000)⟩, ⟨269, true, (325883/1000000)⟩, ⟨247, false, (54683/100000)⟩, ⟨69, true, (336753/1000000)⟩, ⟨25, true, (2201/6250)⟩, ⟨479, true, (47333/200000)⟩, ⟨126, true, (151731/500000)⟩, ⟨469, true, (151731/500000)⟩, ⟨157, true, (2387/20000)⟩, ⟨268, true, (127913/1000000)⟩, ⟨689, true, (86887/500000)⟩, ⟨136, true, (86609/500000)⟩, ⟨467, true, (139883/1000000)⟩, ⟨267, true, (139883/1000000)⟩, ⟨59, true, (18099/125000)⟩, ⟨248, true, (26893/200000)⟩, ⟨245, true, (165503/500000)⟩, ⟨18, true, (192459/500000)⟩, ⟨457, false, (260227/1000000)⟩, ⟨347, false, (279359/500000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 31, 32, 33, 34, 35, 40, 41, 44, 46, 56, 58, 62, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 50, 64, 31, 34, 10, 57], ⟨457, true, (38697/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 51, 65, 32, 68, 2], ⟨467, false, (60951/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 52, 66, 33, 65, 30], ⟨789, true, (184023/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 31, 22, 30, 78, 38, 74], ⟨16, true, (40307/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [41, 34, 64, 9, 47, 40], ⟨456, false, (85511/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [44, 56, 8, 65, 21, 5], ⟨68, false, (129873/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 60, 36, 62, 68, 35], ⟨137, true, (91953/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [9, 61, 37, 63, 48, 2], ⟨457, false, (64503/250000)⟩⟩]
def state55 : List Endpoint := [⟨457, false, (64503/250000)⟩, ⟨137, true, (91953/500000)⟩, ⟨68, false, (129873/500000)⟩, ⟨456, false, (85511/250000)⟩, ⟨16, true, (40307/200000)⟩, ⟨789, true, (184023/1000000)⟩, ⟨467, false, (60951/250000)⟩, ⟨457, true, (38697/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [46, 58, 21, 62, 4, 29], ⟨67, true, (1886/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [47, 59, 22, 63, 16, 54], ⟨127, false, (178969/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [48, 60, 23, 64, 34, 29], ⟨267, true, (141123/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [49, 61, 24, 65, 29, 36], ⟨467, true, (141123/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [50, 62, 25, 66, 54, 13], ⟨479, false, (178969/500000)⟩⟩, ⟨.polynomial 64, [87, 86, 12], ⟨45, true, (85197/250000)⟩⟩, ⟨.polynomial 65, [10, 84, 67], ⟨18, true, (77507/200000)⟩⟩, ⟨.polynomial 99, [6, 27, 65], ⟨69, true, (337879/1000000)⟩⟩]
def state56 : List Endpoint := [⟨69, true, (337879/1000000)⟩, ⟨18, true, (77507/200000)⟩, ⟨45, true, (85197/250000)⟩, ⟨479, false, (178969/500000)⟩, ⟨467, true, (141123/1000000)⟩, ⟨267, true, (141123/1000000)⟩, ⟨127, false, (178969/500000)⟩, ⟨67, true, (1886/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 67, [24, 80, 75], ⟨239, true, (94481/250000)⟩⟩, ⟨.polynomial 68, [84, 83, 27], ⟨245, true, (332363/1000000)⟩⟩, ⟨.polynomial 2, [85, 42, 36], ⟨124, true, (144469/200000)⟩⟩, ⟨.polynomial 104, [86, 8, 7], ⟨247, true, (187623/500000)⟩⟩, ⟨.polynomial 3, [87, 39, 45], ⟨249, true, (144469/200000)⟩⟩, ⟨.polynomial 71, [10, 85, 71], ⟨269, true, (327123/1000000)⟩⟩, ⟨.polynomial 100, [51, 25, 75], ⟨138, true, (99309/250000)⟩⟩, ⟨.polynomial 73, [83, 26, 74], ⟨378, true, (158509/500000)⟩⟩]
def state57 : List Endpoint := [⟨378, true, (158509/500000)⟩, ⟨138, true, (99309/250000)⟩, ⟨269, true, (327123/1000000)⟩, ⟨249, true, (144469/200000)⟩, ⟨247, true, (187623/500000)⟩, ⟨124, true, (144469/200000)⟩, ⟨245, true, (332363/1000000)⟩, ⟨239, true, (94481/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [80, 12, 78], ⟨146, true, (327123/1000000)⟩⟩, ⟨.polynomial 76, [51, 36, 77], ⟨158, true, (458967/1000000)⟩⟩, ⟨.polynomial 77, [80, 39, 76], ⟨169, true, (315849/1000000)⟩⟩, ⟨.polynomial 4, [103, 99, 49, 43, 76], ⟨28, true, (13421/100000)⟩⟩, ⟨.polynomial 79, [100, 99, 60, 13, 76], ⟨15, true, (27531/200000)⟩⟩, ⟨.polynomial 80, [97, 8, 12, 62, 73], ⟨234, true, (67311/500000)⟩⟩, ⟨.polynomial 12, [0, 47, 11, 91, 44], ⟨248, true, (68791/500000)⟩⟩, ⟨.polynomial 101, [13, 46, 12, 88, 77], ⟨145, true, (7239/50000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (7239/50000)⟩, ⟨248, true, (68791/500000)⟩, ⟨234, true, (67311/500000)⟩, ⟨15, true, (27531/200000)⟩, ⟨28, true, (13421/100000)⟩, ⟨169, true, (315849/1000000)⟩, ⟨158, true, (458967/1000000)⟩, ⟨146, true, (327123/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 81, [18, 87, 3, 89, 73], ⟨59, true, (145409/1000000)⟩⟩, ⟨.polynomial 82, [91, 88, 90, 7, 74], ⟨589, true, (83877/500000)⟩⟩, ⟨.polynomial 105, [30, 84, 18, 88, 72], ⟨67, true, (120957/1000000)⟩⟩, ⟨.polynomial 83, [59, 85, 13, 89, 73], ⟨267, true, (141401/1000000)⟩⟩, ⟨.polynomial 84, [11, 86, 61, 90, 74], ⟨467, true, (141401/1000000)⟩⟩, ⟨.polynomial 85, [111, 102, 110, 17, 29], ⟨27, true, (84389/500000)⟩⟩, ⟨.polynomial 107, [112, 42, 111, 61, 30], ⟨79, true, (1981/15625)⟩⟩, ⟨.polynomial 88, [93, 9, 99, 20, 32, 106, 59], ⟨136, true, (88511/500000)⟩⟩]
def state59 : List Endpoint := [⟨136, true, (88511/500000)⟩, ⟨79, true, (1981/15625)⟩, ⟨27, true, (84389/500000)⟩, ⟨467, true, (141401/1000000)⟩, ⟨267, true, (141401/1000000)⟩, ⟨67, true, (120957/1000000)⟩, ⟨589, true, (83877/500000)⟩, ⟨59, true, (145409/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨136, true, (88511/500000)⟩, ⟨79, true, (1981/15625)⟩, ⟨27, true, (84389/500000)⟩, ⟨467, true, (141401/1000000)⟩, ⟨267, true, (141401/1000000)⟩, ⟨67, true, (120957/1000000)⟩, ⟨589, true, (83877/500000)⟩, ⟨59, true, (145409/1000000)⟩, ⟨145, true, (7239/50000)⟩, ⟨248, true, (68791/500000)⟩, ⟨28, true, (13421/100000)⟩, ⟨169, true, (315849/1000000)⟩, ⟨146, true, (327123/1000000)⟩, ⟨378, true, (158509/500000)⟩, ⟨138, true, (99309/250000)⟩, ⟨269, true, (327123/1000000)⟩, ⟨249, true, (144469/200000)⟩, ⟨124, true, (144469/200000)⟩, ⟨245, true, (332363/1000000)⟩, ⟨239, true, (94481/250000)⟩, ⟨18, true, (77507/200000)⟩, ⟨45, true, (85197/250000)⟩, ⟨479, false, (178969/500000)⟩, ⟨127, false, (178969/500000)⟩, ⟨457, false, (64503/250000)⟩, ⟨68, false, (129873/500000)⟩, ⟨789, true, (184023/1000000)⟩, ⟨467, false, (60951/250000)⟩, ⟨457, true, (38697/250000)⟩, ⟨78, false, (266129/500000)⟩, ⟨469, false, (114403/250000)⟩, ⟨146, false, (219273/500000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨269, false, (219273/500000)⟩, ⟨126, false, (114403/250000)⟩, ⟨236, true, (123071/1000000)⟩, ⟨179, true, (129849/1000000)⟩, ⟨134, false, (214221/250000)⟩, ⟨148, true, (376717/1000000)⟩, ⟨247, false, (54683/100000)⟩, ⟨126, true, (151731/500000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨56, false, (112473/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 30, 32, 34, 37, 38, 39, 40, 41, 42, 44, 46, 47, 49, 53, 54, 57, 60, 64, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 89, [53, 16, 26, 69, 52, 9, 39], ⟨689, true, (35509/200000)⟩⟩, ⟨.polynomial 102, [39, 36, 15, 70, 64, 41, 38], ⟨268, true, (26031/200000)⟩⟩, ⟨.polynomial 93, [63, 42, 68, 2, 21, 58, 43], ⟨237, true, (24061/125000)⟩⟩, ⟨.polynomial 30, [72, 39, 18, 61, 19, 59, 26], ⟨469, true, (306411/1000000)⟩⟩, ⟨.polynomial 30, [73, 40, 19, 62, 20, 60, 34], ⟨127, true, (239671/1000000)⟩⟩, ⟨.polynomial 35, [79, 57, 11, 10, 12, 58, 55], ⟨567, true, (22443/200000)⟩⟩, ⟨.polynomial 95, [64, 5, 60, 2, 44, 58, 47], ⟨478, true, (48249/250000)⟩⟩, ⟨.polynomial 96, [24, 59, 19, 73, 76, 43, 29], ⟨126, true, (306411/1000000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (306411/1000000)⟩, ⟨478, true, (48249/250000)⟩, ⟨567, true, (22443/200000)⟩, ⟨127, true, (239671/1000000)⟩, ⟨469, true, (306411/1000000)⟩, ⟨237, true, (24061/125000)⟩, ⟨268, true, (26031/200000)⟩, ⟨689, true, (35509/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 96, [25, 60, 20, 74, 77, 44, 42], ⟨479, true, (239671/1000000)⟩⟩, ⟨.polynomial 97, [11, 84, 76], ⟨25, true, (177389/500000)⟩⟩, ⟨.polynomial 42, [15, 82, 63], ⟨78, true, (306957/1000000)⟩⟩, ⟨.polynomial 98, [16, 12, 63], ⟨69, true, (340741/1000000)⟩⟩, ⟨.polynomial 44, [9, 78, 73], ⟨239, true, (47311/125000)⟩⟩, ⟨.polynomial 103, [62, 8, 71], ⟨247, false, (33989/62500)⟩⟩, ⟨.polynomial 109, [6, 47, 25], ⟨129, true, (91857/500000)⟩⟩, ⟨.polynomial 50, [19, 81, 67], ⟨269, true, (327401/1000000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (327401/1000000)⟩, ⟨129, true, (91857/500000)⟩, ⟨247, false, (33989/62500)⟩, ⟨239, true, (47311/125000)⟩, ⟨69, true, (340741/1000000)⟩, ⟨78, true, (306957/1000000)⟩, ⟨25, true, (177389/500000)⟩, ⟨479, true, (239671/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 53, [74, 19, 72], ⟨146, true, (327401/1000000)⟩⟩, ⟨.polynomial 110, [48, 13, 28], ⟨149, true, (91857/500000)⟩⟩, ⟨.polynomial 54, [76, 11, 72], ⟨148, true, (94749/250000)⟩⟩, ⟨.polynomial 56, [32, 48], ⟨38, true, (38019/250000)⟩⟩, ⟨.polynomial 111, [44, 47], ⟨456, false, (169371/500000)⟩⟩, ⟨.polynomial 61, [29], ⟨134, false, (42761/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 16, 27, 97, 95, 79, 33], ⟨179, true, (129853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [52, 76, 95, 28, 44, 51, 83], ⟨456, true, (147091/1000000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (147091/1000000)⟩, ⟨179, true, (129853/1000000)⟩, ⟨134, false, (42761/50000)⟩, ⟨456, false, (169371/500000)⟩, ⟨38, true, (38019/250000)⟩, ⟨148, true, (94749/250000)⟩, ⟨149, true, (91857/500000)⟩, ⟨146, true, (327401/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨456, true, (147091/1000000)⟩, ⟨179, true, (129853/1000000)⟩, ⟨134, false, (42761/50000)⟩, ⟨456, false, (169371/500000)⟩, ⟨38, true, (38019/250000)⟩, ⟨148, true, (94749/250000)⟩, ⟨149, true, (91857/500000)⟩, ⟨146, true, (327401/1000000)⟩, ⟨269, true, (327401/1000000)⟩, ⟨129, true, (91857/500000)⟩, ⟨247, false, (33989/62500)⟩, ⟨239, true, (47311/125000)⟩, ⟨69, true, (340741/1000000)⟩, ⟨78, true, (306957/1000000)⟩, ⟨25, true, (177389/500000)⟩, ⟨479, true, (239671/1000000)⟩, ⟨126, true, (306411/1000000)⟩, ⟨469, true, (306411/1000000)⟩, ⟨268, true, (26031/200000)⟩, ⟨689, true, (35509/200000)⟩, ⟨136, true, (88511/500000)⟩, ⟨79, true, (1981/15625)⟩, ⟨467, true, (141401/1000000)⟩, ⟨267, true, (141401/1000000)⟩, ⟨248, true, (68791/500000)⟩, ⟨28, true, (13421/100000)⟩, ⟨378, true, (158509/500000)⟩, ⟨245, true, (332363/1000000)⟩, ⟨18, true, (77507/200000)⟩, ⟨68, false, (129873/500000)⟩, ⟨789, true, (184023/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨378, false, (414737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 23, 24, 25, 27, 28, 33, 34, 37, 42, 44, 49, 50, 56, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [40, 19, 12, 60, 66, 58, 11], ⟨236, true, (123291/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [41, 31, 22, 14, 67, 59, 12], ⟨237, true, (9649/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [41, 9, 18, 59, 41], ⟨126, false, (228047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [42, 10, 19, 60, 41, 12], ⟨269, false, (436601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [14, 26, 27, 61, 62, 56, 30], ⟨368, true, (131309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [43, 22, 13, 62, 44, 11], ⟨146, false, (436601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [44, 23, 14, 63, 44], ⟨469, false, (228047/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [3, 49, 62, 30, 32, 36, 47], ⟨78, false, (66229/125000)⟩⟩]
def state63 : List Endpoint := [⟨78, false, (66229/125000)⟩, ⟨469, false, (228047/500000)⟩, ⟨146, false, (436601/1000000)⟩, ⟨368, true, (131309/1000000)⟩, ⟨269, false, (436601/1000000)⟩, ⟨126, false, (228047/500000)⟩, ⟨237, true, (9649/50000)⟩, ⟨236, true, (123291/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 50, 63, 31, 35, 8, 56], ⟨457, true, (38877/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [5, 51, 64, 32, 66, 2], ⟨467, false, (12099/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 52, 65, 33, 64, 29], ⟨789, true, (185647/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 30, 19, 29, 76, 39, 72], ⟨16, true, (203019/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [45, 55, 7, 63, 16, 4], ⟨68, false, (129057/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [7, 59, 35, 60, 66, 33], ⟨137, true, (37107/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [8, 60, 36, 61, 48, 17], ⟨457, false, (255983/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [47, 57, 16, 61, 3, 27], ⟨67, true, (121931/1000000)⟩⟩]
def state64 : List Endpoint := [⟨67, true, (121931/1000000)⟩, ⟨457, false, (255983/1000000)⟩, ⟨137, true, (37107/200000)⟩, ⟨68, false, (129057/500000)⟩, ⟨16, true, (203019/1000000)⟩, ⟨789, true, (185647/1000000)⟩, ⟨467, false, (12099/50000)⟩, ⟨457, true, (38877/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [48, 58, 17, 62, 13, 53], ⟨127, false, (178731/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [49, 59, 18, 63, 33, 25], ⟨267, true, (1137/8000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [50, 60, 19, 64, 25, 35], ⟨467, true, (1137/8000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [51, 61, 20, 65, 54, 12], ⟨479, false, (178731/500000)⟩⟩, ⟨.polynomial 64, [84, 83, 11], ⟨45, true, (85377/250000)⟩⟩, ⟨.polynomial 65, [9, 81, 66], ⟨18, true, (389019/1000000)⟩⟩, ⟨.polynomial 99, [6, 43, 64], ⟨69, true, (68343/200000)⟩⟩, ⟨.polynomial 67, [21, 78, 73], ⟨239, true, (18949/50000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (18949/50000)⟩, ⟨69, true, (68343/200000)⟩, ⟨18, true, (389019/1000000)⟩, ⟨45, true, (85377/250000)⟩, ⟨479, false, (178731/500000)⟩, ⟨467, true, (1137/8000)⟩, ⟨267, true, (1137/8000)⟩, ⟨127, false, (178731/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 68, [81, 80, 24], ⟨245, true, (333091/1000000)⟩⟩, ⟨.polynomial 2, [82, 41, 32], ⟨124, true, (181703/250000)⟩⟩, ⟨.polynomial 3, [83, 34, 43], ⟨249, true, (181703/250000)⟩⟩, ⟨.polynomial 71, [9, 82, 69], ⟨269, true, (21/64)⟩⟩, ⟨.polynomial 100, [48, 23, 73], ⟨138, true, (401331/1000000)⟩⟩, ⟨.polynomial 73, [80, 24, 72], ⟨378, true, (317309/1000000)⟩⟩, ⟨.polynomial 74, [77, 11, 76], ⟨146, true, (21/64)⟩⟩, ⟨.polynomial 77, [77, 32, 73], ⟨169, true, (315853/1000000)⟩⟩]
def state66 : List Endpoint := [⟨169, true, (315853/1000000)⟩, ⟨146, true, (21/64)⟩, ⟨378, true, (317309/1000000)⟩, ⟨138, true, (401331/1000000)⟩, ⟨269, true, (21/64)⟩, ⟨249, true, (181703/250000)⟩, ⟨124, true, (181703/250000)⟩, ⟨245, true, (333091/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 4, [98, 94, 46, 36, 73], ⟨28, true, (16899/125000)⟩⟩, ⟨.polynomial 80, [91, 6, 9, 57, 69], ⟨234, true, (27321/200000)⟩⟩, ⟨.polynomial 12, [0, 39, 8, 86, 36], ⟨248, true, (139573/1000000)⟩⟩, ⟨.polynomial 101, [10, 41, 9, 83, 73], ⟨145, true, (73467/500000)⟩⟩, ⟨.polynomial 105, [24, 78, 13, 82, 68], ⟨67, true, (2443/20000)⟩⟩, ⟨.polynomial 83, [53, 79, 9, 83, 69], ⟨267, true, (142287/1000000)⟩⟩, ⟨.polynomial 84, [7, 80, 55, 84, 70], ⟨467, true, (142287/1000000)⟩⟩, ⟨.polynomial 107, [103, 70, 102, 54, 24], ⟨79, true, (128881/1000000)⟩⟩]
def state67 : List Endpoint := [⟨79, true, (128881/1000000)⟩, ⟨467, true, (142287/1000000)⟩, ⟨267, true, (142287/1000000)⟩, ⟨67, true, (2443/20000)⟩, ⟨145, true, (73467/500000)⟩, ⟨248, true, (139573/1000000)⟩, ⟨234, true, (27321/200000)⟩, ⟨28, true, (16899/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨79, true, (128881/1000000)⟩, ⟨467, true, (142287/1000000)⟩, ⟨267, true, (142287/1000000)⟩, ⟨67, true, (2443/20000)⟩, ⟨145, true, (73467/500000)⟩, ⟨248, true, (139573/1000000)⟩, ⟨234, true, (27321/200000)⟩, ⟨28, true, (16899/125000)⟩, ⟨169, true, (315853/1000000)⟩, ⟨146, true, (21/64)⟩, ⟨378, true, (317309/1000000)⟩, ⟨138, true, (401331/1000000)⟩, ⟨269, true, (21/64)⟩, ⟨249, true, (181703/250000)⟩, ⟨124, true, (181703/250000)⟩, ⟨245, true, (333091/1000000)⟩, ⟨239, true, (18949/50000)⟩, ⟨18, true, (389019/1000000)⟩, ⟨45, true, (85377/250000)⟩, ⟨479, false, (178731/500000)⟩, ⟨127, false, (178731/500000)⟩, ⟨457, false, (255983/1000000)⟩, ⟨137, true, (37107/200000)⟩, ⟨68, false, (129057/500000)⟩, ⟨789, true, (185647/1000000)⟩, ⟨467, false, (12099/50000)⟩, ⟨457, true, (38877/250000)⟩, ⟨78, false, (66229/125000)⟩, ⟨469, false, (228047/500000)⟩, ⟨146, false, (436601/1000000)⟩, ⟨269, false, (436601/1000000)⟩, ⟨126, false, (228047/500000)⟩, ⟨236, true, (123291/1000000)⟩, ⟨179, true, (129853/1000000)⟩, ⟨134, false, (42761/50000)⟩, ⟨148, true, (94749/250000)⟩, ⟨247, false, (33989/62500)⟩, ⟨126, true, (306411/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 42, 45, 50, 56, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 88, [51, 6, 56, 14, 22, 62, 36], ⟨136, true, (89691/500000)⟩⟩, ⟨.polynomial 89, [49, 14, 25, 63, 48, 6, 37], ⟨689, true, (179909/1000000)⟩⟩, ⟨.polynomial 102, [37, 34, 13, 64, 59, 39, 36], ⟨268, true, (131599/1000000)⟩⟩, ⟨.polynomial 93, [58, 40, 63, 2, 19, 54, 42], ⟨237, true, (38783/200000)⟩⟩, ⟨.polynomial 30, [66, 37, 16, 56, 17, 55, 24], ⟨469, true, (308243/1000000)⟩⟩, ⟨.polynomial 30, [67, 38, 17, 57, 18, 56, 33], ⟨127, true, (48317/200000)⟩⟩, ⟨.polynomial 95, [58, 4, 55, 1, 41, 53, 45], ⟨478, true, (194447/1000000)⟩⟩, ⟨.polynomial 96, [21, 54, 16, 67, 69, 40, 26], ⟨126, true, (308243/1000000)⟩⟩]
def state68 : List Endpoint := [⟨126, true, (308243/1000000)⟩, ⟨478, true, (194447/1000000)⟩, ⟨127, true, (48317/200000)⟩, ⟨469, true, (308243/1000000)⟩, ⟨237, true, (38783/200000)⟩, ⟨268, true, (131599/1000000)⟩, ⟨689, true, (179909/1000000)⟩, ⟨136, true, (89691/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 96, [22, 55, 17, 68, 70, 41, 39], ⟨479, true, (48317/200000)⟩⟩, ⟨.polynomial 98, [12, 9, 56], ⟨69, true, (344031/1000000)⟩⟩, ⟨.polynomial 44, [6, 70, 65], ⟨239, true, (75983/200000)⟩⟩, ⟨.polynomial 103, [56, 5, 63], ⟨247, false, (54191/100000)⟩⟩, ⟨.polynomial 109, [4, 42, 20], ⟨129, true, (37499/200000)⟩⟩, ⟨.polynomial 50, [15, 73, 60], ⟨269, true, (328287/1000000)⟩⟩, ⟨.polynomial 53, [66, 15, 65], ⟨146, true, (328287/1000000)⟩⟩, ⟨.polynomial 110, [44, 10, 23], ⟨149, true, (37499/200000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (37499/200000)⟩, ⟨146, true, (328287/1000000)⟩, ⟨269, true, (328287/1000000)⟩, ⟨129, true, (37499/200000)⟩, ⟨247, false, (54191/100000)⟩, ⟨239, true, (75983/200000)⟩, ⟨69, true, (344031/1000000)⟩, ⟨479, true, (48317/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 54, [68, 9, 65], ⟨148, true, (380447/1000000)⟩⟩, ⟨.polynomial 111, [38, 42], ⟨456, false, (167647/500000)⟩⟩, ⟨.polynomial 61, [22], ⟨134, false, (426533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [46, 67, 84, 22, 37, 45, 73], ⟨456, true, (147591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 18, 10, 85, 90, 83, 9], ⟨236, true, (61721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [66, 6, 13, 83, 66], ⟨126, false, (56901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 7, 14, 84, 66, 9], ⟨269, false, (435313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [11, 24, 25, 85, 86, 80, 33], ⟨368, true, (65747/500000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (65747/500000)⟩, ⟨269, false, (435313/1000000)⟩, ⟨126, false, (56901/125000)⟩, ⟨236, true, (61721/500000)⟩, ⟨456, true, (147591/1000000)⟩, ⟨134, false, (426533/500000)⟩, ⟨456, false, (167647/500000)⟩, ⟨148, true, (380447/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨368, true, (65747/500000)⟩, ⟨269, false, (435313/1000000)⟩, ⟨126, false, (56901/125000)⟩, ⟨236, true, (61721/500000)⟩, ⟨456, true, (147591/1000000)⟩, ⟨134, false, (426533/500000)⟩, ⟨456, false, (167647/500000)⟩, ⟨148, true, (380447/1000000)⟩, ⟨149, true, (37499/200000)⟩, ⟨146, true, (328287/1000000)⟩, ⟨269, true, (328287/1000000)⟩, ⟨247, false, (54191/100000)⟩, ⟨239, true, (75983/200000)⟩, ⟨69, true, (344031/1000000)⟩, ⟨479, true, (48317/200000)⟩, ⟨126, true, (308243/1000000)⟩, ⟨469, true, (308243/1000000)⟩, ⟨268, true, (131599/1000000)⟩, ⟨689, true, (179909/1000000)⟩, ⟨136, true, (89691/500000)⟩, ⟨79, true, (128881/1000000)⟩, ⟨467, true, (142287/1000000)⟩, ⟨267, true, (142287/1000000)⟩, ⟨248, true, (139573/1000000)⟩, ⟨28, true, (16899/125000)⟩, ⟨169, true, (315853/1000000)⟩, ⟨245, true, (333091/1000000)⟩, ⟨18, true, (389019/1000000)⟩, ⟨68, false, (129057/500000)⟩, ⟨179, true, (129853/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 29, 31, 32, 39, 41, 47, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 16, 10, 54, 37, 8], ⟨146, false, (435313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [37, 17, 11, 55, 37], ⟨469, false, (56901/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,8, true⟩, [3, 41, 54, 24, 26, 30, 40], ⟨78, false, (66031/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 42, 55, 25, 29, 7, 48], ⟨457, true, (31191/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [5, 43, 56, 26, 58, 2], ⟨467, false, (240839/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [6, 44, 57, 27, 56, 23], ⟨789, true, (186701/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 24, 16, 23, 67, 33, 64], ⟨16, true, (6371/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [6, 50, 28, 51, 57, 26], ⟨137, true, (46647/250000)⟩⟩]
def state71 : List Endpoint := [⟨137, true, (46647/250000)⟩, ⟨16, true, (6371/31250)⟩, ⟨789, true, (186701/1000000)⟩, ⟨467, false, (240839/1000000)⟩, ⟨457, true, (31191/200000)⟩, ⟨78, false, (66031/125000)⟩, ⟨469, false, (56901/125000)⟩, ⟨146, false, (435313/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [7, 51, 29, 52, 40, 14], ⟨457, false, (254087/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [40, 48, 38, 52, 2, 22], ⟨67, true, (6143/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [41, 49, 39, 53, 12, 45], ⟨127, false, (71437/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [42, 50, 40, 54, 26, 21], ⟨267, true, (71367/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [43, 51, 41, 55, 21, 28], ⟨467, true, (71367/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [44, 52, 42, 56, 46, 11], ⟨479, false, (71437/200000)⟩⟩, ⟨.polynomial 64, [74, 73, 10], ⟨45, true, (68391/200000)⟩⟩, ⟨.polynomial 65, [8, 72, 57], ⟨18, true, (24367/62500)⟩⟩]
def state72 : List Endpoint := [⟨18, true, (24367/62500)⟩, ⟨45, true, (68391/200000)⟩, ⟨479, false, (71437/200000)⟩, ⟨467, true, (71367/500000)⟩, ⟨267, true, (71367/500000)⟩, ⟨127, false, (71437/200000)⟩, ⟨67, true, (6143/50000)⟩, ⟨457, false, (254087/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 99, [6, 36, 55], ⟨69, true, (344741/1000000)⟩⟩, ⟨.polynomial 68, [71, 70, 21], ⟨245, true, (333591/1000000)⟩⟩, ⟨.polynomial 2, [72, 33, 27], ⟨124, true, (72953/100000)⟩⟩, ⟨.polynomial 3, [73, 29, 35], ⟨249, true, (72953/100000)⟩⟩, ⟨.polynomial 71, [8, 72, 59], ⟨269, true, (164367/500000)⟩⟩, ⟨.polynomial 100, [40, 21, 63], ⟨138, true, (100969/250000)⟩⟩, ⟨.polynomial 73, [70, 22, 62], ⟨378, true, (158747/500000)⟩⟩, ⟨.polynomial 74, [67, 10, 66], ⟨146, true, (164367/500000)⟩⟩]
def state73 : List Endpoint := [⟨146, true, (164367/500000)⟩, ⟨378, true, (158747/500000)⟩, ⟨138, true, (100969/250000)⟩, ⟨269, true, (164367/500000)⟩, ⟨249, true, (72953/100000)⟩, ⟨124, true, (72953/100000)⟩, ⟨245, true, (333591/1000000)⟩, ⟨69, true, (344741/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 80, [79, 4, 36, 47, 58], ⟨234, true, (8619/62500)⟩⟩, ⟨.polynomial 12, [0, 32, 6, 74, 30], ⟨248, true, (70517/500000)⟩⟩, ⟨.polynomial 101, [8, 34, 7, 71, 62], ⟨145, true, (74383/500000)⟩⟩, ⟨.polynomial 105, [20, 66, 10, 70, 58], ⟨67, true, (6151/50000)⟩⟩, ⟨.polynomial 83, [43, 67, 7, 71, 59], ⟨267, true, (71417/500000)⟩⟩, ⟨.polynomial 84, [5, 68, 45, 72, 60], ⟨467, true, (71417/500000)⟩⟩, ⟨.polynomial 107, [90, 60, 89, 44, 21], ⟨79, true, (8159/62500)⟩⟩, ⟨.polynomial 88, [74, 6, 79, 12, 23, 85, 42], ⟨136, true, (90443/500000)⟩⟩]
def state74 : List Endpoint := [⟨136, true, (90443/500000)⟩, ⟨79, true, (8159/62500)⟩, ⟨467, true, (71417/500000)⟩, ⟨267, true, (71417/500000)⟩, ⟨67, true, (6151/50000)⟩, ⟨145, true, (74383/500000)⟩, ⟨248, true, (70517/500000)⟩, ⟨234, true, (8619/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 89, [72, 12, 26, 86, 71, 6, 43], ⟨689, true, (90721/500000)⟩⟩, ⟨.polynomial 102, [40, 36, 11, 87, 82, 48, 38], ⟨268, true, (66343/500000)⟩⟩, ⟨.polynomial 93, [81, 49, 86, 2, 46, 77, 65], ⟨237, true, (194873/1000000)⟩⟩, ⟨.polynomial 30, [89, 64, 14, 79, 15, 78, 24], ⟨469, true, (309349/1000000)⟩⟩, ⟨.polynomial 30, [90, 65, 15, 80, 16, 79, 34], ⟨127, true, (121367/500000)⟩⟩, ⟨.polynomial 95, [81, 4, 78, 1, 44, 76, 68], ⟨478, true, (39073/200000)⟩⟩, ⟨.polynomial 96, [19, 77, 14, 90, 92, 67, 24], ⟨126, true, (309349/1000000)⟩⟩, ⟨.polynomial 96, [20, 78, 15, 91, 93, 68, 41], ⟨479, true, (121367/500000)⟩⟩]
def state75 : List Endpoint := [⟨479, true, (121367/500000)⟩, ⟨126, true, (309349/1000000)⟩, ⟨478, true, (39073/200000)⟩, ⟨127, true, (121367/500000)⟩, ⟨469, true, (309349/1000000)⟩, ⟨237, true, (194873/1000000)⟩, ⟨268, true, (66343/500000)⟩, ⟨689, true, (90721/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨479, true, (121367/500000)⟩, ⟨126, true, (309349/1000000)⟩, ⟨478, true, (39073/200000)⟩, ⟨127, true, (121367/500000)⟩, ⟨469, true, (309349/1000000)⟩, ⟨237, true, (194873/1000000)⟩, ⟨268, true, (66343/500000)⟩, ⟨689, true, (90721/500000)⟩, ⟨136, true, (90443/500000)⟩, ⟨79, true, (8159/62500)⟩, ⟨467, true, (71417/500000)⟩, ⟨267, true, (71417/500000)⟩, ⟨67, true, (6151/50000)⟩, ⟨145, true, (74383/500000)⟩, ⟨248, true, (70517/500000)⟩, ⟨378, true, (158747/500000)⟩, ⟨18, true, (24367/62500)⟩, ⟨45, true, (68391/200000)⟩, ⟨457, false, (254087/1000000)⟩, ⟨467, false, (240839/1000000)⟩, ⟨457, true, (31191/200000)⟩, ⟨78, false, (66031/125000)⟩, ⟨146, false, (435313/1000000)⟩, ⟨269, false, (435313/1000000)⟩, ⟨169, true, (315853/1000000)⟩, ⟨179, true, (129853/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 24, 25, 31, 35, 36, 37, 39, 41, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 98, [12, 9, 35], ⟨69, true, (86641/250000)⟩⟩, ⟨.polynomial 44, [6, 49, 44], ⟨239, true, (380873/1000000)⟩⟩, ⟨.polynomial 103, [35, 5, 42], ⟨247, false, (540761/1000000)⟩⟩, ⟨.polynomial 109, [4, 26, 27], ⟨129, true, (189889/1000000)⟩⟩, ⟨.polynomial 50, [15, 52, 39], ⟨269, true, (164417/500000)⟩⟩, ⟨.polynomial 53, [45, 15, 44], ⟨146, true, (164417/500000)⟩⟩, ⟨.polynomial 110, [28, 10, 30], ⟨149, true, (189889/1000000)⟩⟩, ⟨.polynomial 54, [47, 9, 44], ⟨148, true, (76273/200000)⟩⟩]
def state76 : List Endpoint := [⟨148, true, (76273/200000)⟩, ⟨149, true, (189889/1000000)⟩, ⟨146, true, (164417/500000)⟩, ⟨269, true, (164417/500000)⟩, ⟨129, true, (189889/1000000)⟩, ⟨247, false, (540761/1000000)⟩, ⟨239, true, (380873/1000000)⟩, ⟨69, true, (86641/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 111, [26, 27], ⟨456, false, (13293/40000)⟩⟩, ⟨.polynomial 61, [22], ⟨134, false, (425617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [31, 46, 63, 22, 27, 30, 52], ⟨456, true, (18489/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [45, 18, 10, 64, 69, 62, 9], ⟨236, true, (15443/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [45, 6, 13, 62, 45], ⟨126, false, (454661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [46, 7, 14, 63, 45, 9], ⟨269, false, (27157/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [11, 24, 25, 64, 65, 59, 29], ⟨368, true, (16451/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [47, 19, 10, 65, 48, 8], ⟨146, false, (27157/62500)⟩⟩]
def state77 : List Endpoint := [⟨146, false, (27157/62500)⟩, ⟨368, true, (16451/125000)⟩, ⟨269, false, (27157/62500)⟩, ⟨126, false, (454661/1000000)⟩, ⟨236, true, (15443/125000)⟩, ⟨456, true, (18489/125000)⟩, ⟨134, false, (425617/500000)⟩, ⟨456, false, (13293/40000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [48, 20, 11, 66, 48], ⟨469, false, (454661/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [3, 52, 65, 28, 64, 24], ⟨789, true, (187373/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [48, 25, 13, 24, 75, 34, 72], ⟨16, true, (204377/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [3, 58, 29, 59, 69, 6], ⟨267, false, (240131/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 59, 30, 60, 66, 28], ⟨137, true, (93627/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [5, 60, 31, 61, 49, 12], ⟨457, false, (252543/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [49, 57, 47, 61, 3, 21], ⟨67, true, (61771/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [50, 58, 48, 62, 10, 54], ⟨127, false, (178507/500000)⟩⟩]
def state78 : List Endpoint := [⟨127, false, (178507/500000)⟩, ⟨67, true, (61771/500000)⟩, ⟨457, false, (252543/1000000)⟩, ⟨137, true, (93627/500000)⟩, ⟨267, false, (240131/1000000)⟩, ⟨16, true, (204377/1000000)⟩, ⟨789, true, (187373/1000000)⟩, ⟨469, false, (454661/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [51, 59, 49, 63, 25, 19], ⟨267, true, (28621/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [52, 60, 50, 64, 19, 29], ⟨467, true, (28621/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [53, 61, 51, 65, 55, 9], ⟨479, false, (178507/500000)⟩⟩, ⟨.polynomial 65, [8, 80, 65], ⟨18, true, (390377/1000000)⟩⟩, ⟨.polynomial 99, [5, 37, 63], ⟨69, true, (173543/500000)⟩⟩, ⟨.polynomial 68, [79, 78, 18], ⟨245, true, (41739/125000)⟩⟩, ⟨.polynomial 2, [80, 31, 24], ⟨124, true, (731183/1000000)⟩⟩, ⟨.polynomial 3, [81, 26, 35], ⟨249, true, (731183/1000000)⟩⟩]
def state79 : List Endpoint := [⟨249, true, (731183/1000000)⟩, ⟨124, true, (731183/1000000)⟩, ⟨245, true, (41739/125000)⟩, ⟨69, true, (173543/500000)⟩, ⟨18, true, (390377/1000000)⟩, ⟨479, false, (178507/500000)⟩, ⟨467, true, (28621/200000)⟩, ⟨267, true, (28621/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 71, [7, 80, 67], ⟨269, true, (65821/200000)⟩⟩, ⟨.polynomial 100, [41, 18, 71], ⟨138, true, (202747/500000)⟩⟩, ⟨.polynomial 73, [78, 19, 70], ⟨378, true, (39701/125000)⟩⟩, ⟨.polynomial 74, [75, 9, 74], ⟨146, true, (65821/200000)⟩⟩, ⟨.polynomial 80, [87, 4, 34, 50, 66], ⟨234, true, (69433/500000)⟩⟩, ⟨.polynomial 12, [0, 29, 6, 82, 27], ⟨248, true, (71049/500000)⟩⟩, ⟨.polynomial 101, [8, 31, 7, 79, 70], ⟨145, true, (74961/500000)⟩⟩, ⟨.polynomial 105, [20, 74, 10, 78, 66], ⟨67, true, (123659/1000000)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (123659/1000000)⟩, ⟨145, true, (74961/500000)⟩, ⟨248, true, (71049/500000)⟩, ⟨234, true, (69433/500000)⟩, ⟨146, true, (65821/200000)⟩, ⟨378, true, (39701/125000)⟩, ⟨138, true, (202747/500000)⟩, ⟨269, true, (65821/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨67, true, (123659/1000000)⟩, ⟨145, true, (74961/500000)⟩, ⟨248, true, (71049/500000)⟩, ⟨234, true, (69433/500000)⟩, ⟨146, true, (65821/200000)⟩, ⟨378, true, (39701/125000)⟩, ⟨138, true, (202747/500000)⟩, ⟨269, true, (65821/200000)⟩, ⟨249, true, (731183/1000000)⟩, ⟨124, true, (731183/1000000)⟩, ⟨18, true, (390377/1000000)⟩, ⟨479, false, (178507/500000)⟩, ⟨127, false, (178507/500000)⟩, ⟨457, false, (252543/1000000)⟩, ⟨137, true, (93627/500000)⟩, ⟨267, false, (240131/1000000)⟩, ⟨789, true, (187373/1000000)⟩, ⟨469, false, (454661/1000000)⟩, ⟨146, false, (27157/62500)⟩, ⟨269, false, (27157/62500)⟩, ⟨236, true, (15443/125000)⟩, ⟨134, false, (425617/500000)⟩, ⟨148, true, (76273/200000)⟩, ⟨247, false, (540761/1000000)⟩, ⟨239, true, (380873/1000000)⟩, ⟨479, true, (121367/500000)⟩, ⟨126, true, (309349/1000000)⟩, ⟨127, true, (121367/500000)⟩, ⟨469, true, (309349/1000000)⟩, ⟨169, true, (315853/1000000)⟩, ⟨579, true, (115077/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 16, 18, 19, 20, 22, 23, 24, 26, 28, 30, 32, 37, 38, 40, 41, 43, 44, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 83, [26, 38, 7, 42, 31], ⟨267, true, (28633/200000)⟩⟩, ⟨.polynomial 84, [5, 39, 29, 43, 32], ⟨467, true, (28633/200000)⟩⟩, ⟨.polynomial 107, [57, 32, 56, 27, 15], ⟨79, true, (26353/200000)⟩⟩, ⟨.polynomial 112, [30, 41, 51, 45, 18], ⟨179, true, (5201/40000)⟩⟩, ⟨.polynomial 88, [46, 7, 49, 13, 18, 53, 27], ⟨136, true, (90917/500000)⟩⟩, ⟨.polynomial 89, [44, 13, 21, 54, 43, 7, 28], ⟨689, true, (182411/1000000)⟩⟩, ⟨.polynomial 102, [28, 26, 12, 55, 52, 32, 27], ⟨268, true, (16681/125000)⟩⟩, ⟨.polynomial 93, [51, 33, 55, 2, 31, 49, 38], ⟨237, true, (48887/250000)⟩⟩]
def state81 : List Endpoint := [⟨237, true, (48887/250000)⟩, ⟨268, true, (16681/125000)⟩, ⟨689, true, (182411/1000000)⟩, ⟨136, true, (90917/500000)⟩, ⟨179, true, (5201/40000)⟩, ⟨79, true, (26353/200000)⟩, ⟨467, true, (28633/200000)⟩, ⟨267, true, (28633/200000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 30, [57, 4, 15, 51, 16, 50, 20], ⟨469, true, (310069/1000000)⟩⟩, ⟨.polynomial 30, [58, 5, 16, 52, 17, 51, 26], ⟨127, true, (60869/250000)⟩⟩, ⟨.polynomial 95, [53, 4, 50, 1, 32, 48, 41], ⟨478, true, (195949/1000000)⟩⟩, ⟨.polynomial 96, [20, 49, 15, 59, 60, 7, 22], ⟨126, true, (310069/1000000)⟩⟩, ⟨.polynomial 98, [12, 9, 50], ⟨69, true, (43553/125000)⟩⟩, ⟨.polynomial 44, [5, 61, 57], ⟨239, true, (95387/250000)⟩⟩, ⟨.polynomial 103, [50, 4, 57], ⟨247, false, (540019/1000000)⟩⟩, ⟨.polynomial 109, [3, 34, 44], ⟨129, true, (19141/100000)⟩⟩]
def state82 : List Endpoint := [⟨129, true, (19141/100000)⟩, ⟨247, false, (540019/1000000)⟩, ⟨239, true, (95387/250000)⟩, ⟨69, true, (43553/125000)⟩, ⟨126, true, (310069/1000000)⟩, ⟨478, true, (195949/1000000)⟩, ⟨127, true, (60869/250000)⟩, ⟨469, true, (310069/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 50, [15, 64, 54], ⟨269, true, (65833/200000)⟩⟩, ⟨.polynomial 53, [60, 15, 59], ⟨146, true, (65833/200000)⟩⟩, ⟨.polynomial 110, [36, 9, 47], ⟨149, true, (19141/100000)⟩⟩, ⟨.polynomial 54, [62, 8, 59], ⟨148, true, (381949/1000000)⟩⟩, ⟨.polynomial 61, [21], ⟨134, false, (425039/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 15, 8, 73, 78, 71, 7], ⟨236, true, (3863/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [58, 4, 10, 71, 58], ⟨126, false, (45433/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [59, 5, 11, 72, 58, 7], ⟨269, false, (21701/50000)⟩⟩]
def state83 : List Endpoint := [⟨269, false, (21701/50000)⟩, ⟨126, false, (45433/100000)⟩, ⟨236, true, (3863/31250)⟩, ⟨134, false, (425039/500000)⟩, ⟨148, true, (381949/1000000)⟩, ⟨149, true, (19141/100000)⟩, ⟨146, true, (65833/200000)⟩, ⟨269, true, (65833/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨269, false, (21701/50000)⟩, ⟨126, false, (45433/100000)⟩, ⟨236, true, (3863/31250)⟩, ⟨134, false, (425039/500000)⟩, ⟨148, true, (381949/1000000)⟩, ⟨149, true, (19141/100000)⟩, ⟨146, true, (65833/200000)⟩, ⟨269, true, (65833/200000)⟩, ⟨247, false, (540019/1000000)⟩, ⟨69, true, (43553/125000)⟩, ⟨126, true, (310069/1000000)⟩, ⟨127, true, (60869/250000)⟩, ⟨469, true, (310069/1000000)⟩, ⟨268, true, (16681/125000)⟩, ⟨689, true, (182411/1000000)⟩, ⟨136, true, (90917/500000)⟩, ⟨179, true, (5201/40000)⟩, ⟨79, true, (26353/200000)⟩, ⟨467, true, (28633/200000)⟩, ⟨267, true, (28633/200000)⟩, ⟨378, true, (39701/125000)⟩, ⟨18, true, (390377/1000000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 29, 34, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [8, 18, 19, 39, 40, 36, 20], ⟨368, true, (131681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [27, 13, 8, 40, 28, 6], ⟨146, false, (21701/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [28, 14, 9, 41, 28], ⟨469, false, (45433/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [3, 31, 41, 22, 40, 17], ⟨789, true, (187793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [28, 18, 11, 17, 48, 25, 47], ⟨16, true, (204679/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [3, 37, 23, 38, 44, 6], ⟨267, false, (239699/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [28, 34, 22, 38, 1, 15], ⟨67, true, (62013/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [29, 35, 23, 39, 8, 32], ⟨127, false, (178453/500000)⟩⟩]
def state84 : List Endpoint := [⟨127, false, (178453/500000)⟩, ⟨67, true, (62013/500000)⟩, ⟨267, false, (239699/1000000)⟩, ⟨16, true, (204679/1000000)⟩, ⟨789, true, (187793/1000000)⟩, ⟨469, false, (45433/100000)⟩, ⟨146, false, (21701/50000)⟩, ⟨368, true, (131681/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [30, 36, 24, 40, 18, 15], ⟨267, true, (7167/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [31, 37, 25, 41, 15, 21], ⟨467, true, (7167/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [32, 38, 26, 42, 33, 7], ⟨479, false, (178453/500000)⟩⟩, ⟨.polynomial 99, [4, 28, 39], ⟨69, true, (348791/1000000)⟩⟩, ⟨.polynomial 2, [51, 22, 18], ⟨124, true, (366117/500000)⟩⟩, ⟨.polynomial 3, [52, 20, 25], ⟨249, true, (366117/500000)⟩⟩, ⟨.polynomial 71, [5, 52, 42], ⟨269, true, (16467/50000)⟩⟩, ⟨.polynomial 100, [30, 14, 46], ⟨138, true, (81303/200000)⟩⟩]
def state85 : List Endpoint := [⟨138, true, (81303/200000)⟩, ⟨269, true, (16467/50000)⟩, ⟨249, true, (366117/500000)⟩, ⟨124, true, (366117/500000)⟩, ⟨69, true, (348791/1000000)⟩, ⟨479, false, (178453/500000)⟩, ⟨467, true, (7167/50000)⟩, ⟨267, true, (7167/50000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 73, [51, 15, 45], ⟨378, true, (317681/1000000)⟩⟩, ⟨.polynomial 74, [50, 7, 49], ⟨146, true, (16467/50000)⟩⟩, ⟨.polynomial 105, [13, 46, 6, 50, 40], ⟨67, true, (124109/1000000)⟩⟩, ⟨.polynomial 113, [21, 1, 58, 34, 20], ⟨346, true, (126829/1000000)⟩⟩, ⟨.polynomial 83, [30, 48, 5, 52, 42], ⟨267, true, (7169/50000)⟩⟩, ⟨.polynomial 84, [3, 49, 33, 53, 43], ⟨467, true, (7169/50000)⟩⟩, ⟨.polynomial 112, [33, 50, 60, 54, 16], ⟨179, true, (32637/250000)⟩⟩, ⟨.polynomial 102, [27, 25, 7, 62, 59, 33, 26], ⟨268, true, (133937/1000000)⟩⟩]
def state86 : List Endpoint := [⟨268, true, (133937/1000000)⟩, ⟨179, true, (32637/250000)⟩, ⟨467, true, (7169/50000)⟩, ⟨267, true, (7169/50000)⟩, ⟨346, true, (126829/1000000)⟩, ⟨67, true, (124109/1000000)⟩, ⟨146, true, (16467/50000)⟩, ⟨378, true, (317681/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨268, true, (133937/1000000)⟩, ⟨179, true, (32637/250000)⟩, ⟨467, true, (7169/50000)⟩, ⟨267, true, (7169/50000)⟩, ⟨346, true, (126829/1000000)⟩, ⟨67, true, (124109/1000000)⟩, ⟨146, true, (16467/50000)⟩, ⟨378, true, (317681/1000000)⟩, ⟨269, true, (16467/50000)⟩, ⟨249, true, (366117/500000)⟩, ⟨124, true, (366117/500000)⟩, ⟨479, false, (178453/500000)⟩, ⟨127, false, (178453/500000)⟩, ⟨789, true, (187793/1000000)⟩, ⟨469, false, (45433/100000)⟩, ⟨126, false, (45433/100000)⟩, ⟨169, false, (414737/1000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨249, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 20, 21, 25, 46, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 30, [29, 1, 8, 24, 9, 23, 12], ⟨469, true, (155317/500000)⟩⟩, ⟨.polynomial 30, [30, 2, 9, 25, 10, 24, 15], ⟨127, true, (244023/1000000)⟩⟩, ⟨.polynomial 96, [12, 21, 8, 30, 31, 3, 13], ⟨126, true, (155317/500000)⟩⟩, ⟨.polynomial 96, [13, 22, 9, 31, 32, 4, 18], ⟨479, true, (244023/1000000)⟩⟩, ⟨.polynomial 42, [9, 35, 24], ⟨78, true, (310109/1000000)⟩⟩, ⟨.polynomial 46, [34, 2, 11], ⟨124, true, (366487/500000)⟩⟩, ⟨.polynomial 48, [35, 14, 5], ⟨249, true, (366487/500000)⟩⟩, ⟨.polynomial 114, [4, 7, 29], ⟨128, true, (537571/1000000)⟩⟩]
def state87 : List Endpoint := [⟨128, true, (537571/1000000)⟩, ⟨249, true, (366487/500000)⟩, ⟨124, true, (366487/500000)⟩, ⟨78, true, (310109/1000000)⟩, ⟨479, true, (244023/1000000)⟩, ⟨126, true, (155317/500000)⟩, ⟨127, true, (244023/1000000)⟩, ⟨469, true, (155317/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 49, [11, 8, 28], ⟨278, true, (370317/1000000)⟩⟩, ⟨.polynomial 50, [12, 37, 28], ⟨269, true, (16469/50000)⟩⟩, ⟨.polynomial 52, [14, 36, 12], ⟨347, true, (363209/1000000)⟩⟩, ⟨.polynomial 53, [35, 13, 34], ⟨146, true, (16469/50000)⟩⟩, ⟨.polynomial 115, [33, 13, 25], ⟨189, true, (411341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [31, 12, 3, 42, 31], ⟨469, false, (90823/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [30, 33, 15, 37, 31, 0], ⟨479, false, (178413/500000)⟩⟩]
def state88 : List Endpoint := [⟨479, false, (178413/500000)⟩, ⟨469, false, (90823/200000)⟩, ⟨189, true, (411341/1000000)⟩, ⟨146, true, (16469/50000)⟩, ⟨347, true, (363209/1000000)⟩, ⟨269, true, (16469/50000)⟩, ⟨278, true, (370317/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-537571/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-366487/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-366487/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-411341/1000000),[])]
def factor4 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-126829/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-363209/1000000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-16469/50000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-310109/1000000),[])]
def factor8 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-244023/1000000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-16469/50000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9]), ((-370317/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-244023/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation13
def factor13 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation15
def factor15 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation16
def terms : SignedPoly := earSupportTerms (9,7,3,8,4) true (34421689/25000000)
end CoordinateRelation16
def factor16 : Polynomial := [((25501039/25000000),[10, 13]), ((178413/500000),[3, 10]), ((-25501039/25000000),[13]), ((-25501039/25000000),[11, 12]), ((-178413/500000),[11]), ((25501039/25000000),[3, 12]), ((-34421689/25000000),[3, 8]), ((34421689/25000000),[9]), ((-34421689/25000000),[9, 10]), ((34421689/25000000),[8, 11])]
def factor17 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-317681/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨128, true, (537571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((537571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (366487/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((366487/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (366487/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((366487/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (411341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((411341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (126829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((126829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (363209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((363209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (16469/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((16469/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (310109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((310109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (244023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((244023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (16469/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((16469/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨278, true, (370317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)
    change (((370317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (244023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((244023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 9 7 3 8 4 true (3049/10000) (1409/2500) (3049/10000) (34421689/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (9,7,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨379, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,3,8) true (1409/2500) (317681/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨378, true, (317681/1000000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.terms) hs (by decide +kernel) hr
    have hU := hb (⟨479, false, (178413/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,9)) ≤ (((178413/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (4,8,9)) :=
      Bracket.read_sound (b := (4,8,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (4,8,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor16
    norm_num [CoordinateRelation16.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (317681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((317681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(423291/1000000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((487/800),(220/251)), ((57347/125000),(404029/500000)), ((43301/200000),(270613/500000)), ((303801/1000000),(549013/1000000)), ((447903/1000000),(696187/1000000)), ((837069/1000000),1), ((31/251),(92793/200000)), ((31/251),(313/800)), ((830239/1000000),1)]

def box0 : Box := [((31/251),(92793/200000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((487/800),(220/251)), ((214767/500000),(812679/1000000)), ((43301/200000),(109423/200000)), ((43301/200000),(143127/250000)), ((216807/500000),(156699/200000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(313/800)), ((830239/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(273971/500000)⟩, ⟨1,12,false,(313/800)⟩, ⟨2,5,true,(487/800)⟩, ⟨3,13,true,(830239/1000000)⟩, ⟨4,6,false,(812679/1000000)⟩, ⟨5,8,false,(143127/250000)⟩, ⟨6,7,false,(109423/200000)⟩, ⟨7,9,true,(216807/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(92793/200000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((487/800),(220/251)), ((457923/1000000),(812679/1000000)), ((43301/200000),(541347/1000000)), ((10707/40000),(35433/62500)), ((110703/250000),(350639/500000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(313/800)), ((830239/1000000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(10707/40000)⟩, ⟨9,6,true,(90577/200000)⟩, ⟨10,9,true,(110703/250000)⟩, ⟨11,9,false,(350639/500000)⟩, ⟨12,8,false,(568623/1000000)⟩, ⟨13,6,true,(457923/1000000)⟩, ⟨14,8,false,(35433/62500)⟩, ⟨15,7,false,(541347/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(423291/1000000)), ((31/251),(92793/200000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((487/800),(220/251)), ((229379/500000),(32323/40000)), ((43301/200000),(270613/500000)), ((303097/1000000),(549013/1000000)), ((111951/250000),(348143/500000)), ((163501/200000),1), ((31/251),(92793/200000)), ((31/251),(313/800)), ((830239/1000000),1)]
def cutGroup2 : List Cut := [⟨16,8,false,(549013/1000000)⟩, ⟨17,0,false,(423291/1000000)⟩, ⟨4,6,false,(32323/40000)⟩, ⟨8,8,true,(303097/1000000)⟩, ⟨10,9,true,(111951/250000)⟩, ⟨11,9,false,(348143/500000)⟩, ⟨13,6,true,(229379/500000)⟩, ⟨15,7,false,(270613/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,6,false,(404029/500000)⟩, ⟨18,10,true,(837069/1000000)⟩, ⟨8,8,true,(303801/1000000)⟩, ⟨10,9,true,(447903/1000000)⟩, ⟨11,9,false,(696187/1000000)⟩, ⟨13,6,true,(57347/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  exact coordinate_bounds p hbox hs hstate88


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-406276713227/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-141789122511/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-70277953449/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((864306267/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((2348168053061/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-6183529/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-962862252943/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3384912032829/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-422166443/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-15334424920131/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((6489/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1628997018271/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((482553245913/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-10050404351571/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,9,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb18 := (Bracket.fact (3,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb19 := (Bracket.fact (8,1,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,1,6) true) :: tb19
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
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

def seeds : List Endpoint := [⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨139, false, (93348181/160640000)⟩, ⟨138, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨357, false, (143745949/251000000)⟩, ⟨347, false, (37041139827/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (25780882046959/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨89, false, (220/251)⟩, ⟨78, false, (143742937/251000000)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (41155453/50400800)⟩, ⟨38, false, (115194321/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (2284021/5020000)⟩, ⟨27, false, (359006454423/1000000000000)⟩, ⟨25, false, (32056958117487/50200000000000)⟩, ⟨24, false, (31804779317487/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (14563913899/40160000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (3569590353/12550000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (141789122511/1000000000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (93348181/160640000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((93348181/160640000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (67151959/160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((67151959/160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (93348181/160640000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((93348181/160640000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (143745949/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((143745949/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (37041139827/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((37041139827/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (67151959/160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((67151959/160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (25780882046959/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((25780882046959/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (143742937/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((143742937/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41155453/50400800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41155453/50400800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (115194321/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((115194321/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (2284021/5020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((2284021/5020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (359006454423/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((359006454423/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (32056958117487/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((32056958117487/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (31804779317487/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((31804779317487/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (14563913899/40160000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14563913899/40160000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (3569590353/12550000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-3569590353/12550000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (141789122511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-141789122511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(-1,[156, 679]), (1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(-1,[16, 679]), (1,[67, 169]), (-1,[69, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(1,[127]), (-1,[279]), (-1,[129]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (1,[479]), (-1,[149]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 75, 47], ⟨39, true, (327789/1000000)⟩⟩, ⟨.polynomial 1, [15, 70, 44], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [14, 71, 63], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [91, 79, 89, 86, 21], ⟨37, true, (90247/500000)⟩⟩, ⟨.polynomial 4, [87, 78, 85, 80, 22], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [95, 75, 94, 78, 32], ⟨123, true, (115523/1000000)⟩⟩, ⟨.polynomial 6, [76, 67, 75, 68, 18], ⟨126, true, (230777/1000000)⟩⟩, ⟨.polynomial 7, [1, 62, 79, 64, 11], ⟨234, true, (28719/250000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (28719/250000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨123, true, (115523/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90247/500000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩, ⟨39, true, (327789/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 58, 64, 61, 15], ⟨136, true, (62243/500000)⟩⟩, ⟨.polynomial 9, [1, 50, 79, 64, 17], ⟨248, true, (110203/1000000)⟩⟩, ⟨.polynomial 10, [0, 54, 77, 55, 25], ⟨489, true, (114121/1000000)⟩⟩, ⟨.polynomial 11, [80, 51, 78, 54, 25], ⟨469, true, (230777/1000000)⟩⟩, ⟨.polynomial 11, [26, 9, 81, 52, 79], ⟨146, false, (124939/200000)⟩⟩, ⟨.polynomial 12, [95, 57, 94, 58, 33], ⟨589, true, (111679/1000000)⟩⟩, ⟨.polynomial 13, [71, 49, 5, 56, 1], ⟨137, true, (2437/20000)⟩⟩, ⟨.polynomial 14, [100, 76, 92, 84, 12], ⟨26, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (102863/1000000)⟩, ⟨137, true, (2437/20000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨146, false, (124939/200000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (114121/1000000)⟩, ⟨248, true, (110203/1000000)⟩, ⟨136, true, (62243/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [85, 54, 82, 59, 14], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 16, [101, 82, 100, 85, 42], ⟨457, true, (19273/200000)⟩⟩, ⟨.polynomial 17, [101, 78, 94, 83, 43], ⟨578, true, (36137/250000)⟩⟩, ⟨.polynomial 18, [101, 48, 97, 0, 36], ⟨568, true, (5447/40000)⟩⟩, ⟨.polynomial 19, [92, 9, 78, 75, 22], ⟨248, true, (114677/1000000)⟩⟩, ⟨.polynomial 20, [100, 7, 95, 57, 21], ⟨59, true, (128941/1000000)⟩⟩, ⟨.polynomial 21, [70, 0, 68, 105, 69, 104, 45], ⟨789, true, (144283/1000000)⟩⟩, ⟨.polynomial 22, [58, 15, 73, 93, 8, 92, 36], ⟨136, true, (168543/1000000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (168543/1000000)⟩, ⟨789, true, (144283/1000000)⟩, ⟨59, true, (128941/1000000)⟩, ⟨248, true, (114677/1000000)⟩, ⟨568, true, (5447/40000)⟩, ⟨578, true, (36137/250000)⟩, ⟨457, true, (19273/200000)⟩, ⟨456, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [53, 91, 1, 93, 52, 3, 37], ⟨689, true, (172569/1000000)⟩⟩, ⟨.polynomial 24, [59, 24, 103, 76, 105, 74, 27], ⟨16, true, (62849/500000)⟩⟩, ⟨.polynomial 25, [69, 73, 61, 80, 68, 75, 29], ⟨467, true, (117573/1000000)⟩⟩, ⟨.polynomial 26, [69, 73, 59, 81, 68, 74, 30], ⟨478, true, (147341/1000000)⟩⟩, ⟨.polynomial 27, [97, 59, 89, 70, 95, 63, 25], ⟨127, true, (196509/1000000)⟩⟩, ⟨.polynomial 28, [57, 109, 24, 63, 106, 61, 29], ⟨67, true, (4233/40000)⟩⟩, ⟨.polynomial 29, [77, 93, 89, 82, 101, 62, 30], ⟨237, true, (134823/1000000)⟩⟩, ⟨.polynomial 30, [100, 61, 92, 72, 98, 65, 28], ⟨128, true, (16683/50000)⟩⟩]
def state3 : List Endpoint := [⟨128, true, (16683/50000)⟩, ⟨237, true, (134823/1000000)⟩, ⟨67, true, (4233/40000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨478, true, (147341/1000000)⟩, ⟨467, true, (117573/1000000)⟩, ⟨16, true, (62849/500000)⟩, ⟨689, true, (172569/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨128, true, (16683/50000)⟩, ⟨237, true, (134823/1000000)⟩, ⟨67, true, (4233/40000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨478, true, (147341/1000000)⟩, ⟨467, true, (117573/1000000)⟩, ⟨16, true, (62849/500000)⟩, ⟨689, true, (172569/1000000)⟩, ⟨136, true, (168543/1000000)⟩, ⟨59, true, (128941/1000000)⟩, ⟨248, true, (114677/1000000)⟩, ⟨568, true, (5447/40000)⟩, ⟨457, true, (19273/200000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90247/500000)⟩, ⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨139, false, (93348181/160640000)⟩, ⟨358, false, (92793/200000)⟩, ⟨357, false, (143745949/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (25780882046959/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (41155453/50400800)⟩, ⟨38, false, (115194321/251000000)⟩, ⟨29, false, (2284021/5020000)⟩, ⟨25, false, (32056958117487/50200000000000)⟩, ⟨24, false, (31804779317487/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 20, 25, 27, 28, 32, 33, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 74, 76, 77, 79, 80, 82, 87, 89, 90, 91, 93, 96, 97, 98, 99, 101, 102, 104, 106, 110, 111, 114, 115, 116, 117, 121, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [41, 0, 59, 45, 60, 43, 20], ⟨267, true, (56467/500000)⟩⟩, ⟨.polynomial 32, [72, 42, 16, 3, 10, 43, 33], ⟨567, true, (100801/1000000)⟩⟩, ⟨.polynomial 33, [21, 20, 55], ⟨39, true, (376733/1000000)⟩⟩, ⟨.polynomial 34, [76, 75, 15], ⟨45, true, (56473/200000)⟩⟩, ⟨.polynomial 35, [10, 73, 49], ⟨18, true, (155849/500000)⟩⟩, ⟨.polynomial 36, [7, 74, 47], ⟨78, true, (11673/40000)⟩⟩, ⟨.polynomial 37, [8, 24, 47], ⟨69, true, (18879/62500)⟩⟩, ⟨.polynomial 38, [76, 39, 14], ⟨69, false, (305463/500000)⟩⟩]
def state4 : List Endpoint := [⟨69, false, (305463/500000)⟩, ⟨69, true, (18879/62500)⟩, ⟨78, true, (11673/40000)⟩, ⟨18, true, (155849/500000)⟩, ⟨45, true, (56473/200000)⟩, ⟨39, true, (376733/1000000)⟩, ⟨567, true, (100801/1000000)⟩, ⟨267, true, (56467/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [9, 67, 61], ⟨239, true, (320823/1000000)⟩⟩, ⟨.polynomial 40, [74, 72, 22], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 41, [41, 75, 27], ⟨146, false, (276359/500000)⟩⟩, ⟨.polynomial 42, [76, 10, 16], ⟨247, true, (323507/1000000)⟩⟩, ⟨.polynomial 43, [77, 41, 28], ⟨269, false, (276359/500000)⟩⟩, ⟨.polynomial 44, [12, 72, 54], ⟨269, true, (149467/500000)⟩⟩, ⟨.polynomial 45, [64, 19, 60], ⟨146, true, (303573/1000000)⟩⟩, ⟨.polynomial 46, [65, 19, 58], ⟨148, true, (333341/1000000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (333341/1000000)⟩, ⟨146, true, (303573/1000000)⟩, ⟨269, true, (149467/500000)⟩, ⟨269, false, (276359/500000)⟩, ⟨247, true, (323507/1000000)⟩, ⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (320823/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [64, 14, 62], ⟨156, true, (286801/1000000)⟩⟩, ⟨.polynomial 48, [8, 39], ⟨123, true, (138583/1000000)⟩⟩, ⟨.polynomial 49, [62, 5], ⟨129, true, (64129/500000)⟩⟩, ⟨.polynomial 50, [73, 43], ⟨358, true, (12281/100000)⟩⟩, ⟨.polynomial 51, [64, 9], ⟨149, true, (64129/500000)⟩⟩, ⟨.polynomial 52, [5, 41], ⟨489, true, (143991/1000000)⟩⟩, ⟨.polynomial 53, [79], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 88, 97, 37, 62, 58], ⟨56, false, (556701/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, false, (556701/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (143991/1000000)⟩, ⟨149, true, (64129/500000)⟩, ⟨358, true, (12281/100000)⟩, ⟨129, true, (64129/500000)⟩, ⟨123, true, (138583/1000000)⟩, ⟨156, true, (286801/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [60, 77, 42, 43, 95, 4, 39], ⟨578, true, (179407/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 23, 27, 97, 95, 72, 69], ⟨179, true, (15509/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 1, 20, 98, 35, 94], ⟨79, true, (58283/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [60, 2, 21, 99, 64, 50], ⟨378, false, (103427/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [20, 69, 1, 30, 99, 39, 43], ⟨578, true, (102499/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 36, 22, 98, 105, 96, 20], ⟨236, true, (117173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 37, 23, 99, 26, 82, 81], ⟨456, true, (130283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [62, 16, 48, 96, 69, 65, 101], ⟨69, false, (29987/50000)⟩⟩]
def state7 : List Endpoint := [⟨69, false, (29987/50000)⟩, ⟨456, true, (130283/1000000)⟩, ⟨236, true, (117173/1000000)⟩, ⟨578, true, (102499/500000)⟩, ⟨378, false, (103427/250000)⟩, ⟨79, true, (58283/500000)⟩, ⟨179, true, (15509/125000)⟩, ⟨578, true, (179407/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨69, false, (29987/50000)⟩, ⟨456, true, (130283/1000000)⟩, ⟨236, true, (117173/1000000)⟩, ⟨578, true, (102499/500000)⟩, ⟨378, false, (103427/250000)⟩, ⟨79, true, (58283/500000)⟩, ⟨179, true, (15509/125000)⟩, ⟨56, false, (556701/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨489, true, (143991/1000000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨123, true, (138583/1000000)⟩, ⟨156, true, (286801/1000000)⟩, ⟨148, true, (333341/1000000)⟩, ⟨146, true, (303573/1000000)⟩, ⟨269, true, (149467/500000)⟩, ⟨247, true, (323507/1000000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (320823/1000000)⟩, ⟨18, true, (155849/500000)⟩, ⟨39, true, (376733/1000000)⟩, ⟨267, true, (56467/500000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨467, true, (117573/1000000)⟩, ⟨689, true, (172569/1000000)⟩, ⟨136, true, (168543/1000000)⟩, ⟨59, true, (128941/1000000)⟩, ⟨248, true, (114677/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (25780882046959/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 27, 29, 31, 35, 37, 39, 40, 41, 42, 49, 52, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [38, 15, 29, 61, 38], ⟨126, false, (239961/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 16, 30, 62, 37, 12], ⟨269, false, (466313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [40, 17, 31, 63, 62, 12], ⟨469, true, (10159/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 18, 32, 64, 61, 53, 49], ⟨569, true, (7871/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [42, 19, 33, 65, 39, 35], ⟨169, false, (5862/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 54, 28, 22, 63, 55, 51], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [43, 30, 28, 67, 69, 60, 58], ⟨368, true, (63341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [43, 4, 23, 68, 69, 18], ⟨126, true, (250301/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (250301/1000000)⟩, ⟨368, true, (63341/500000)⟩, ⟨579, true, (22547/200000)⟩, ⟨169, false, (5862/15625)⟩, ⟨569, true, (7871/50000)⟩, ⟨469, true, (10159/40000)⟩, ⟨269, false, (466313/1000000)⟩, ⟨126, false, (239961/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [44, 5, 24, 69, 36, 64], ⟨268, true, (112747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [45, 6, 25, 70, 47, 19], ⟨146, false, (58869/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [46, 7, 26, 71, 46], ⟨469, false, (484561/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 52, 68, 33, 29, 12, 61], ⟨457, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 53, 69, 34, 68, 37], ⟨789, true, (6913/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 38, 29, 4, 83, 33, 79], ⟨16, true, (41897/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [18, 56, 7, 67, 35, 19, 78], ⟨69, true, (60971/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 60, 39, 64, 70, 41], ⟨137, true, (21291/125000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (21291/125000)⟩, ⟨69, true, (60971/200000)⟩, ⟨16, true, (41897/250000)⟩, ⟨789, true, (6913/40000)⟩, ⟨457, true, (139497/1000000)⟩, ⟨469, false, (484561/1000000)⟩, ⟨146, false, (58869/125000)⟩, ⟨268, true, (112747/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [11, 57, 22, 61, 2, 1], ⟨67, true, (117113/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [12, 58, 23, 62, 29, 19, 36], ⟨237, true, (86481/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [13, 59, 24, 63, 17, 53], ⟨127, false, (346027/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [14, 60, 25, 64, 11, 35], ⟨267, true, (136149/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [15, 61, 26, 65, 35, 17], ⟨467, true, (138209/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [16, 62, 27, 66, 35, 69, 30], ⟨478, true, (165217/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [17, 63, 28, 67, 53, 11], ⟨479, false, (174183/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [18, 64, 29, 68, 36, 19], ⟨567, true, (110117/1000000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (110117/1000000)⟩, ⟨479, false, (174183/500000)⟩, ⟨478, true, (165217/1000000)⟩, ⟨467, true, (138209/1000000)⟩, ⟨267, true, (136149/1000000)⟩, ⟨127, false, (346027/1000000)⟩, ⟨237, true, (86481/500000)⟩, ⟨67, true, (117113/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 1,9, false⟩, [19, 65, 30, 69, 19], ⟨179, false, (11823/62500)⟩⟩, ⟨.polynomial 54, [94, 93, 13], ⟨45, true, (325497/1000000)⟩⟩, ⟨.polynomial 55, [12, 91, 70], ⟨18, true, (88397/250000)⟩⟩, ⟨.polynomial 56, [10, 32, 68], ⟨69, true, (326679/1000000)⟩⟩, ⟨.polynomial 57, [11, 93, 70], ⟨78, true, (303113/1000000)⟩⟩, ⟨.polynomial 58, [11, 86, 80], ⟨239, true, (179481/500000)⟩⟩, ⟨.polynomial 59, [89, 87, 24], ⟨259, true, (59747/200000)⟩⟩, ⟨.polynomial 60, [11, 88, 72], ⟨269, true, (322149/1000000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (322149/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (179481/500000)⟩, ⟨78, true, (303113/1000000)⟩, ⟨69, true, (326679/1000000)⟩, ⟨18, true, (88397/250000)⟩, ⟨45, true, (325497/1000000)⟩, ⟨179, false, (11823/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨269, true, (322149/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (179481/500000)⟩, ⟨78, true, (303113/1000000)⟩, ⟨69, true, (326679/1000000)⟩, ⟨18, true, (88397/250000)⟩, ⟨45, true, (325497/1000000)⟩, ⟨179, false, (11823/62500)⟩, ⟨567, true, (110117/1000000)⟩, ⟨479, false, (174183/500000)⟩, ⟨478, true, (165217/1000000)⟩, ⟨467, true, (138209/1000000)⟩, ⟨127, false, (346027/1000000)⟩, ⟨137, true, (21291/125000)⟩, ⟨789, true, (6913/40000)⟩, ⟨469, false, (484561/1000000)⟩, ⟨146, false, (58869/125000)⟩, ⟨579, true, (22547/200000)⟩, ⟨169, false, (5862/15625)⟩, ⟨569, true, (7871/50000)⟩, ⟨269, false, (466313/1000000)⟩, ⟨126, false, (239961/500000)⟩, ⟨69, false, (29987/50000)⟩, ⟨578, true, (102499/500000)⟩, ⟨179, true, (15509/125000)⟩, ⟨56, false, (556701/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨59, true, (128941/1000000)⟩, ⟨248, true, (114677/1000000)⟩, ⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (25780882046959/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 19, 21, 22, 26, 27, 28, 30, 31, 32, 35, 38, 39, 40, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [47, 11, 44], ⟨146, true, (324209/1000000)⟩⟩, ⟨.polynomial 62, [48, 11, 43], ⟨148, true, (351217/1000000)⟩⟩, ⟨.polynomial 63, [48, 10, 46], ⟨156, true, (296117/1000000)⟩⟩, ⟨.polynomial 64, [47, 27, 43], ⟨169, true, (38759/125000)⟩⟩, ⟨.polynomial 65, [46, 28, 18], ⟨189, true, (389897/1000000)⟩⟩, ⟨.polynomial 66, [67, 66, 32, 10, 43], ⟨15, true, (31413/250000)⟩⟩, ⟨.polynomial 4, [69, 65, 33, 9, 45], ⟨79, true, (118227/1000000)⟩⟩, ⟨.polynomial 67, [65, 62, 9, 35, 40], ⟨234, true, (120601/1000000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (120601/1000000)⟩, ⟨79, true, (118227/1000000)⟩, ⟨15, true, (31413/250000)⟩, ⟨189, true, (389897/1000000)⟩, ⟨169, true, (38759/125000)⟩, ⟨156, true, (296117/1000000)⟩, ⟨148, true, (351217/1000000)⟩, ⟨146, true, (324209/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 9, [0, 6, 65, 58, 39], ⟨248, true, (60981/500000)⟩⟩, ⟨.polynomial 68, [15, 54, 3, 57, 35], ⟨59, true, (137113/1000000)⟩⟩, ⟨.polynomial 69, [66, 6, 10, 9, 25], ⟨126, true, (275053/1000000)⟩⟩, ⟨.polynomial 69, [67, 7, 11, 10, 32], ⟨469, true, (17357/62500)⟩⟩, ⟨.polynomial 70, [1, 52, 12, 56, 30], ⟨267, true, (148039/1000000)⟩⟩, ⟨.polynomial 71, [12, 53, 1, 57, 31], ⟨467, true, (149209/1000000)⟩⟩, ⟨.polynomial 72, [11, 54, 33, 58, 32], ⟨567, true, (56213/500000)⟩⟩, ⟨.polynomial 22, [59, 7, 64, 72, 28, 71, 51], ⟨136, true, (89179/500000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (89179/500000)⟩, ⟨567, true, (56213/500000)⟩, ⟨467, true, (149209/1000000)⟩, ⟨267, true, (148039/1000000)⟩, ⟨469, true, (17357/62500)⟩, ⟨126, true, (275053/1000000)⟩, ⟨59, true, (137113/1000000)⟩, ⟨248, true, (60981/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [57, 71, 30, 72, 56, 7, 52], ⟨689, true, (179057/1000000)⟩⟩, ⟨.polynomial 73, [22, 34, 12, 80, 78, 40, 55], ⟨157, true, (108599/1000000)⟩⟩, ⟨.polynomial 27, [74, 42, 18, 65, 73, 62, 30], ⟨469, true, (306451/1000000)⟩⟩, ⟨.polynomial 28, [59, 24, 12, 62, 23, 61, 48], ⟨67, true, (127791/1000000)⟩⟩, ⟨.polynomial 74, [83, 3, 23, 39, 82, 60, 42], ⟨578, true, (214943/1000000)⟩⟩, ⟨.polynomial 75, [78, 61, 20, 74, 77, 45, 30], ⟨126, true, (19059/62500)⟩⟩, ⟨.polynomial 36, [2, 82, 63], ⟨78, true, (313791/1000000)⟩⟩, ⟨.polynomial 37, [3, 16, 63], ⟨69, true, (169509/500000)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (169509/500000)⟩, ⟨78, true, (313791/1000000)⟩, ⟨126, true, (19059/62500)⟩, ⟨578, true, (214943/1000000)⟩, ⟨67, true, (127791/1000000)⟩, ⟨469, true, (306451/1000000)⟩, ⟨157, true, (108599/1000000)⟩, ⟨689, true, (179057/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨69, true, (169509/500000)⟩, ⟨78, true, (313791/1000000)⟩, ⟨126, true, (19059/62500)⟩, ⟨578, true, (214943/1000000)⟩, ⟨67, true, (127791/1000000)⟩, ⟨469, true, (306451/1000000)⟩, ⟨157, true, (108599/1000000)⟩, ⟨689, true, (179057/1000000)⟩, ⟨136, true, (89179/500000)⟩, ⟨567, true, (56213/500000)⟩, ⟨467, true, (149209/1000000)⟩, ⟨267, true, (148039/1000000)⟩, ⟨59, true, (137113/1000000)⟩, ⟨248, true, (60981/500000)⟩, ⟨234, true, (120601/1000000)⟩, ⟨169, true, (38759/125000)⟩, ⟨259, true, (59747/200000)⟩, ⟨18, true, (88397/250000)⟩, ⟨179, false, (11823/62500)⟩, ⟨146, false, (58869/125000)⟩, ⟨169, false, (5862/15625)⟩, ⟨269, false, (466313/1000000)⟩, ⟨56, false, (556701/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 20, 25, 29, 31, 40, 42, 44, 49, 50, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 80, 83, 84, 85, 87, 88, 89] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [11, 42, 33], ⟨269, true, (334039/1000000)⟩⟩, ⟨.polynomial 45, [39, 11, 37], ⟨146, true, (335209/1000000)⟩⟩, ⟨.polynomial 47, [8, 11, 38], ⟨156, true, (12561/40000)⟩⟩, ⟨.polynomial 49, [18, 24], ⟨129, true, (42183/250000)⟩⟩, ⟨.polynomial 51, [19, 23], ⟨149, true, (83663/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 14, 9, 53, 52, 42, 20], ⟨179, true, (129263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [38, 9, 7, 54, 18, 51], ⟨79, true, (122723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [38, 5, 9, 51, 38], ⟨126, false, (224143/500000)⟩⟩]
def state15 : List Endpoint := [⟨126, false, (224143/500000)⟩, ⟨79, true, (122723/1000000)⟩, ⟨179, true, (129263/1000000)⟩, ⟨149, true, (83663/500000)⟩, ⟨129, true, (42183/250000)⟩, ⟨156, true, (12561/40000)⟩, ⟨146, true, (335209/1000000)⟩, ⟨269, true, (334039/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [39, 6, 10, 52, 38, 4], ⟨269, false, (215191/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [40, 7, 11, 53, 23, 49], ⟨346, true, (119759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 8, 12, 54, 26, 49, 47], ⟨569, true, (171681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [41, 16, 10, 55, 24, 52], ⟨268, true, (120117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [42, 17, 11, 56, 43, 7], ⟨146, false, (431701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [43, 18, 12, 57, 43], ⟨469, false, (28091/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [42, 21, 13, 2, 64, 31, 61], ⟨16, true, (24039/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [41, 13, 23, 5, 42, 38], ⟨456, false, (34797/100000)⟩⟩]
def state16 : List Endpoint := [⟨456, false, (34797/100000)⟩, ⟨16, true, (24039/125000)⟩, ⟨469, false, (28091/62500)⟩, ⟨146, false, (431701/1000000)⟩, ⟨268, true, (120117/1000000)⟩, ⟨569, true, (171681/1000000)⟩, ⟨346, true, (119759/1000000)⟩, ⟨269, false, (215191/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [3, 52, 26, 54, 60, 8], ⟨267, false, (117553/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [4, 53, 27, 55, 40, 1], ⟨457, false, (129251/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,6, false⟩, [38, 51, 12, 54, 3, 18], ⟨67, true, (13171/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [39, 52, 13, 55, 11, 48], ⟨127, false, (13203/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [40, 53, 14, 56, 22, 19], ⟨267, true, (39599/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [41, 54, 15, 57, 19, 26], ⟨467, true, (7953/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [42, 55, 16, 58, 47, 8], ⟨479, false, (66133/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [43, 56, 17, 59, 20, 12], ⟨567, true, (120401/1000000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (120401/1000000)⟩, ⟨479, false, (66133/200000)⟩, ⟨467, true, (7953/50000)⟩, ⟨267, true, (39599/250000)⟩, ⟨127, false, (13203/40000)⟩, ⟨67, true, (13171/100000)⟩, ⟨457, false, (129251/500000)⟩, ⟨267, false, (117553/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨567, true, (120401/1000000)⟩, ⟨479, false, (66133/200000)⟩, ⟨467, true, (7953/50000)⟩, ⟨267, true, (39599/250000)⟩, ⟨127, false, (13203/40000)⟩, ⟨67, true, (13171/100000)⟩, ⟨457, false, (129251/500000)⟩, ⟨267, false, (117553/500000)⟩, ⟨16, true, (24039/125000)⟩, ⟨469, false, (28091/62500)⟩, ⟨146, false, (431701/1000000)⟩, ⟨569, true, (171681/1000000)⟩, ⟨269, false, (215191/500000)⟩, ⟨126, false, (224143/500000)⟩, ⟨79, true, (122723/1000000)⟩, ⟨179, true, (129263/1000000)⟩, ⟨146, true, (335209/1000000)⟩, ⟨269, true, (334039/1000000)⟩, ⟨126, true, (19059/62500)⟩, ⟨469, true, (306451/1000000)⟩, ⟨157, true, (108599/1000000)⟩, ⟨179, false, (11823/62500)⟩, ⟨169, false, (5862/15625)⟩, ⟨56, false, (556701/1000000)⟩, ⟨189, false, (93348181/160640000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 18, 22, 23, 26, 29, 30, 42, 44, 46, 48, 49, 53, 54, 55, 57, 58, 59, 60, 61, 62, 66, 67, 68, 70, 71, 72, 73] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [8, 38, 31], ⟨18, true, (47289/125000)⟩⟩, ⟨.polynomial 56, [6, 15, 30], ⟨69, true, (347433/1000000)⟩⟩, ⟨.polynomial 1, [39, 20, 18], ⟨124, true, (733153/1000000)⟩⟩, ⟨.polynomial 76, [40, 6, 5], ⟨247, true, (51307/125000)⟩⟩, ⟨.polynomial 2, [41, 21, 23], ⟨249, true, (73349/100000)⟩⟩, ⟨.polynomial 60, [8, 40, 34], ⟨269, true, (86099/250000)⟩⟩, ⟨.polynomial 61, [40, 8, 38], ⟨146, true, (17253/50000)⟩⟩, ⟨.polynomial 63, [27, 7, 39], ⟨156, true, (161/500)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (161/500)⟩, ⟨146, true, (17253/50000)⟩, ⟨269, true, (86099/250000)⟩, ⟨249, true, (73349/100000)⟩, ⟨247, true, (51307/125000)⟩, ⟨124, true, (733153/1000000)⟩, ⟨69, true, (347433/1000000)⟩, ⟨18, true, (47289/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 64, [40, 23, 37], ⟨169, true, (315263/1000000)⟩⟩, ⟨.polynomial 77, [17, 38, 7, 41, 31], ⟨67, true, (33449/250000)⟩⟩, ⟨.polynomial 69, [47, 1, 4, 3, 19], ⟨126, true, (65927/200000)⟩⟩, ⟨.polynomial 69, [48, 2, 5, 4, 24], ⟨469, true, (5164/15625)⟩⟩, ⟨.polynomial 70, [1, 41, 6, 44, 34], ⟨267, true, (41771/250000)⟩⟩, ⟨.polynomial 71, [6, 42, 1, 45, 35], ⟨467, true, (83731/500000)⟩⟩, ⟨.polynomial 72, [6, 43, 25, 46, 36], ⟨567, true, (61189/500000)⟩⟩, ⟨.polynomial 16, [56, 51, 55, 11, 21], ⟨27, true, (1449/8000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (1449/8000)⟩, ⟨567, true, (61189/500000)⟩, ⟨467, true, (83731/500000)⟩, ⟨267, true, (41771/250000)⟩, ⟨469, true, (5164/15625)⟩, ⟨126, true, (65927/200000)⟩, ⟨67, true, (33449/250000)⟩, ⟨169, true, (315263/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 78, [0, 45, 6, 51, 23], ⟨79, true, (31143/250000)⟩⟩, ⟨.polynomial 27, [54, 32, 11, 51, 12, 49, 21], ⟨469, true, (340119/1000000)⟩⟩, ⟨.polynomial 28, [47, 17, 1, 49, 16, 48, 42], ⟨67, true, (27217/200000)⟩⟩, ⟨.polynomial 75, [16, 48, 12, 54, 56, 34, 20], ⟨126, true, (84901/250000)⟩⟩, ⟨.polynomial 79, [0, 32, 11], ⟨129, true, (44897/200000)⟩⟩, ⟨.polynomial 44, [8, 56, 50], ⟨269, true, (88271/250000)⟩⟩, ⟨.polynomial 45, [56, 8, 54], ⟨146, true, (176731/500000)⟩⟩, ⟨.polynomial 80, [33, 5, 14], ⟨149, true, (223681/1000000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (223681/1000000)⟩, ⟨146, true, (176731/500000)⟩, ⟨269, true, (88271/250000)⟩, ⟨129, true, (44897/200000)⟩, ⟨126, true, (84901/250000)⟩, ⟨67, true, (27217/200000)⟩, ⟨469, true, (340119/1000000)⟩, ⟨79, true, (31143/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨149, true, (223681/1000000)⟩, ⟨146, true, (176731/500000)⟩, ⟨269, true, (88271/250000)⟩, ⟨129, true, (44897/200000)⟩, ⟨126, true, (84901/250000)⟩, ⟨67, true, (27217/200000)⟩, ⟨469, true, (340119/1000000)⟩, ⟨567, true, (61189/500000)⟩, ⟨467, true, (83731/500000)⟩, ⟨267, true, (41771/250000)⟩, ⟨169, true, (315263/1000000)⟩, ⟨179, false, (11823/62500)⟩, ⟨169, false, (5862/15625)⟩, ⟨56, false, (556701/1000000)⟩, ⟨149, false, (67151959/160000000)⟩, ⟨129, false, (67151959/160000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 15, 45, 46, 47, 49, 50, 51, 52, 53, 56, 57, 58, 59, 61, 63, 64] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [13, 7, 5, 25, 24, 20, 10], ⟨179, true, (13013/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [18, 2, 5, 24, 18], ⟨126, false, (430033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [19, 3, 6, 25, 18, 5], ⟨269, false, (203107/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [19, 9, 5, 26, 20, 3], ⟨146, false, (406677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [20, 10, 6, 27, 20], ⟨469, false, (430411/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [2, 23, 27, 14, 28, 0], ⟨467, false, (5301/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [2, 25, 14, 27, 29, 4], ⟨267, false, (53021/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [19, 25, 6, 26, 5, 22], ⟨127, false, (40109/125000)⟩⟩]
def state21 : List Endpoint := [⟨127, false, (40109/125000)⟩, ⟨267, false, (53021/250000)⟩, ⟨467, false, (5301/25000)⟩, ⟨469, false, (430411/1000000)⟩, ⟨146, false, (406677/1000000)⟩, ⟨269, false, (203107/500000)⟩, ⟨126, false, (430033/1000000)⟩, ⟨179, true, (13013/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [20, 26, 7, 27, 12, 10], ⟨267, true, (171709/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [21, 27, 8, 28, 10, 15], ⟨467, true, (171931/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [22, 28, 9, 29, 24, 5], ⟨479, false, (160531/500000)⟩⟩, ⟨.polynomial 1, [34, 15, 12], ⟨124, true, (393033/500000)⟩⟩, ⟨.polynomial 76, [35, 3, 2], ⟨247, true, (2729/6250)⟩⟩, ⟨.polynomial 2, [36, 15, 19], ⟨249, true, (786203/1000000)⟩⟩, ⟨.polynomial 60, [5, 36, 32], ⟨269, true, (357709/1000000)⟩⟩, ⟨.polynomial 61, [36, 5, 34], ⟨146, true, (357931/1000000)⟩⟩]
def state22 : List Endpoint := [⟨146, true, (357931/1000000)⟩, ⟨269, true, (357709/1000000)⟩, ⟨249, true, (786203/1000000)⟩, ⟨247, true, (2729/6250)⟩, ⟨124, true, (393033/500000)⟩, ⟨479, false, (160531/500000)⟩, ⟨467, true, (171931/1000000)⟩, ⟨267, true, (171709/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [35, 15, 34], ⟨169, true, (31613/100000)⟩⟩, ⟨.polynomial 69, [40, 0, 2, 1, 12], ⟨126, true, (182889/500000)⟩⟩, ⟨.polynomial 69, [41, 1, 3, 2, 16], ⟨469, true, (3661/10000)⟩⟩, ⟨.polynomial 70, [1, 37, 4, 38, 31], ⟨267, true, (11209/62500)⟩⟩, ⟨.polynomial 71, [4, 38, 1, 39, 32], ⟨467, true, (179479/1000000)⟩⟩, ⟨.polynomial 81, [8, 39, 43, 0, 14], ⟨479, true, (270171/1000000)⟩⟩, ⟨.polynomial 82, [43, 40, 0, 41, 16], ⟨179, true, (31857/200000)⟩⟩, ⟨.polynomial 27, [46, 0, 8, 44, 9, 42, 15], ⟨469, true, (23607/62500)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (23607/62500)⟩, ⟨179, true, (31857/200000)⟩, ⟨479, true, (270171/1000000)⟩, ⟨467, true, (179479/1000000)⟩, ⟨267, true, (11209/62500)⟩, ⟨469, true, (3661/10000)⟩, ⟨126, true, (182889/500000)⟩, ⟨169, true, (31613/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨469, true, (23607/62500)⟩, ⟨179, true, (31857/200000)⟩, ⟨467, true, (179479/1000000)⟩, ⟨267, true, (11209/62500)⟩, ⟨146, true, (357931/1000000)⟩, ⟨269, true, (357709/1000000)⟩, ⟨124, true, (393033/500000)⟩, ⟨479, false, (160531/500000)⟩, ⟨127, false, (40109/125000)⟩, ⟨126, false, (430033/1000000)⟩, ⟨179, false, (11823/62500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 4, 8, 9, 12, 13, 16, 22, 35, 40, 41, 42, 43, 45, 46, 47] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 75, [6, 13, 4, 16, 17, 1, 7], ⟨126, true, (377513/1000000)⟩⟩, ⟨.polynomial 75, [7, 14, 5, 17, 18, 2, 10], ⟨479, true, (5637/20000)⟩⟩, ⟨.polynomial 41, [14, 19, 1], ⟨146, false, (202991/500000)⟩⟩, ⟨.polynomial 43, [20, 8, 3], ⟨249, true, (828421/1000000)⟩⟩, ⟨.polynomial 83, [12, 20, 14], ⟨129, false, (5213/12500)⟩⟩, ⟨.polynomial 44, [8, 21, 18], ⟨269, true, (11417/31250)⟩⟩, ⟨.polynomial 45, [21, 8, 20], ⟨146, true, (365479/1000000)⟩⟩, ⟨.polynomial 45, [4, 9, 21], ⟨147, false, (133503/1000000)⟩⟩]
def state24 : List Endpoint := [⟨147, false, (133503/1000000)⟩, ⟨146, true, (365479/1000000)⟩, ⟨269, true, (11417/31250)⟩, ⟨129, false, (5213/12500)⟩, ⟨249, true, (828421/1000000)⟩, ⟨146, false, (202991/500000)⟩, ⟨479, true, (5637/20000)⟩, ⟨126, true, (377513/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 84, [0, 6, 9], ⟨149, true, (19227/62500)⟩⟩, ⟨.polynomial 85, [24, 16, 19], ⟨149, false, (41723/100000)⟩⟩, ⟨.polynomial 86, [24, 11, 23], ⟨169, true, (69057/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [23, 4, 10, 28, 23], ⟨126, false, (13063/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [24, 5, 11, 29, 8, 3], ⟨469, true, (189037/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 0, 7, 30, 25, 4], ⟨146, false, (385509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [25, 1, 8, 31, 25], ⟨469, false, (418151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [26, 2, 9, 32, 10, 5], ⟨169, false, (372879/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, false, (372879/1000000)⟩, ⟨469, false, (418151/1000000)⟩, ⟨146, false, (385509/1000000)⟩, ⟨469, true, (189037/500000)⟩, ⟨126, false, (13063/31250)⟩, ⟨169, true, (69057/200000)⟩, ⟨149, false, (41723/100000)⟩, ⟨149, true, (19227/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [2, 30, 18, 31, 33, 4], ⟨267, false, (193897/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [1, 30, 18, 31, 16, 11], ⟨267, true, (46319/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [2, 31, 19, 32, 11, 5], ⟨467, true, (3709/20000)⟩⟩, ⟨.polynomial 60, [1, 35, 32], ⟨269, true, (92819/250000)⟩⟩, ⟨.polynomial 61, [35, 1, 34], ⟨146, true, (7429/20000)⟩⟩, ⟨.polynomial 69, [38, 10, 1, 0, 6], ⟨126, true, (101651/250000)⟩⟩, ⟨.polynomial 70, [0, 35, 2, 36, 6], ⟨267, true, (194011/1000000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (194011/1000000)⟩, ⟨126, true, (101651/250000)⟩, ⟨146, true, (7429/20000)⟩, ⟨269, true, (92819/250000)⟩, ⟨467, true, (3709/20000)⟩, ⟨267, true, (46319/250000)⟩, ⟨267, false, (193897/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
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
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 6) (low := (194011/1000000)) (high := (193897/1000000))
    hstate26 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmpmp
