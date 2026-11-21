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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpmp

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((3604943350117/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((7466911/251000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2913636056377/138050000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((48781381/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((51347320993/2761000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1747625546527/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((379/8000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-102544751913/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14141746487/1004000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411891945741/627500000000))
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (23253/50000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2600931593/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2600931593/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (24819763887/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((24819763887/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52542907859/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52542907859/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (215608054259/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-215608054259/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,7,9,5,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 77, 69], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [10, 53, 41], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [86, 71, 85, 79, 19], ⟨37, true, (90073/500000)⟩⟩, ⟨.polynomial 3, [80, 71, 78, 72, 20], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [91, 68, 90, 71, 30], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [0, 60, 70, 62, 11], ⟨234, true, (22671/200000)⟩⟩, ⟨.polynomial 6, [0, 47, 69, 63, 19], ⟨346, true, (54859/500000)⟩⟩, ⟨.polynomial 7, [83, 49, 82, 50, 26], ⟨589, true, (111503/1000000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (111503/1000000)⟩, ⟨346, true, (54859/500000)⟩, ⟨234, true, (22671/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90073/500000)⟩, ⟨347, false, (138099/200000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 44, 61, 50, 11], ⟨359, true, (16459/125000)⟩⟩, ⟨.polynomial 9, [73, 40, 68, 49, 11], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [67, 46, 60, 54, 18], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [68, 42, 62, 51, 13], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [90, 4, 80, 55, 29], ⟨489, true, (109129/1000000)⟩⟩, ⟨.polynomial 13, [85, 5, 81, 49, 13], ⟨59, true, (108567/1000000)⟩⟩, ⟨.polynomial 14, [61, 0, 59, 91, 60, 90, 36], ⟨789, true, (68899/500000)⟩⟩, ⟨.polynomial 15, [47, 9, 63, 79, 65, 78, 27], ⟨136, true, (69661/500000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (69661/500000)⟩, ⟨789, true, (68899/500000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨489, true, (109129/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (16459/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 65, 57, 82, 79, 4, 14], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 17, [94, 62, 86, 8, 93, 63, 37], ⟨578, true, (151579/1000000)⟩⟩, ⟨.polynomial 18, [51, 100, 88, 68, 91, 66, 22], ⟨16, true, (118587/1000000)⟩⟩, ⟨.polynomial 19, [59, 64, 50, 73, 58, 65, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [13, 51, 69, 59, 76, 53, 26], ⟨467, true, (94603/1000000)⟩⟩, ⟨.polynomial 21, [14, 50, 69, 60, 75, 54, 27], ⟨469, true, (125693/1000000)⟩⟩, ⟨.polynomial 22, [98, 49, 14, 93, 8, 50, 37], ⟨567, true, (48493/500000)⟩⟩, ⟨.polynomial 23, [17, 57, 87, 72, 18, 2, 32], ⟨267, true, (12139/125000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (12139/125000)⟩, ⟨567, true, (48493/500000)⟩, ⟨469, true, (125693/1000000)⟩, ⟨467, true, (94603/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨16, true, (118587/1000000)⟩, ⟨578, true, (151579/1000000)⟩, ⟨126, true, (29447/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 54, 68, 70, 81, 59, 32], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 25, [47, 22, 102], ⟨357, false, (603349/1000000)⟩⟩, ⟨.polynomial 26, [103, 43, 8], ⟨78, false, (157979/250000)⟩⟩, ⟨.polynomial 27, [8, 97, 60], ⟨18, true, (304587/1000000)⟩⟩, ⟨.polynomial 28, [21, 77, 7], ⟨347, true, (297321/1000000)⟩⟩, ⟨.polynomial 29, [22, 77, 7], ⟨349, true, (328411/1000000)⟩⟩, ⟨.polynomial 30, [70, 9, 64], ⟨146, true, (280603/1000000)⟩⟩, ⟨.polynomial 31, [71, 11, 62], ⟨148, true, (298813/1000000)⟩⟩]
def state3 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨146, true, (280603/1000000)⟩, ⟨349, true, (328411/1000000)⟩, ⟨347, true, (297321/1000000)⟩, ⟨18, true, (304587/1000000)⟩, ⟨78, false, (157979/250000)⟩, ⟨357, false, (603349/1000000)⟩, ⟨479, true, (19969/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [69, 14, 63], ⟨158, true, (337579/1000000)⟩⟩, ⟨.polynomial 33, [5, 39], ⟨13, true, (2183/20000)⟩⟩, ⟨.polynomial 34, [81, 7], ⟨38, true, (106659/1000000)⟩⟩, ⟨.polynomial 35, [82, 9], ⟨358, true, (2289/20000)⟩⟩, ⟨.polynomial 36, [7, 46], ⟨357, true, (162157/1000000)⟩⟩, ⟨.polynomial 37, [31], ⟨123, true, (22671/200000)⟩⟩, ⟨.polynomial 38, [95], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [65, 102, 119, 124, 64, 58], ⟨56, false, (74059/125000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (74059/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (22671/200000)⟩, ⟨357, true, (162157/1000000)⟩, ⟨358, true, (2289/20000)⟩, ⟨38, true, (106659/1000000)⟩, ⟨13, true, (2183/20000)⟩, ⟨158, true, (337579/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (74059/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (22671/200000)⟩, ⟨357, true, (162157/1000000)⟩, ⟨358, true, (2289/20000)⟩, ⟨38, true, (106659/1000000)⟩, ⟨13, true, (2183/20000)⟩, ⟨158, true, (337579/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (280603/1000000)⟩, ⟨349, true, (328411/1000000)⟩, ⟨347, true, (297321/1000000)⟩, ⟨18, true, (304587/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (12139/125000)⟩, ⟨567, true, (48493/500000)⟩, ⟨467, true, (94603/1000000)⟩, ⟨16, true, (118587/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨136, true, (69661/500000)⟩, ⟨789, true, (68899/500000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨489, true, (109129/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (16459/125000)⟩, ⟨589, true, (111503/1000000)⟩, ⟨234, true, (22671/200000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (90073/500000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 41, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 89, 93, 95, 97, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 114, 116, 117, 119, 121, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [48, 68, 29, 30, 91, 75, 65], ⟨457, true, (117361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [49, 69, 30, 31, 89, 5, 28], ⟨578, true, (176407/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [49, 1, 91, 92, 56, 44], ⟨247, false, (14687/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 18, 88, 92, 89, 64, 61], ⟨179, true, (30549/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [49, 2, 87, 93, 96, 9], ⟨37, true, (36319/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [50, 3, 88, 94, 50], ⟨78, false, (37943/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [51, 4, 89, 95, 27, 88], ⟨79, true, (54097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [52, 5, 90, 96, 58, 45, 80], ⟨347, false, (154551/250000)⟩⟩]
def state5 : List Endpoint := [⟨347, false, (154551/250000)⟩, ⟨79, true, (54097/500000)⟩, ⟨78, false, (37943/62500)⟩, ⟨37, true, (36319/200000)⟩, ⟨179, true, (30549/250000)⟩, ⟨247, false, (14687/25000)⟩, ⟨578, true, (176407/1000000)⟩, ⟨457, true, (117361/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [53, 6, 91, 97, 58, 12], ⟨357, false, (492351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [54, 7, 92, 98, 58, 45], ⟨378, false, (54219/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [54, 69, 94, 27, 96, 53], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 70, 95, 28, 102, 78, 77], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [56, 71, 96, 29, 100, 19], ⟨568, true, (7963/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 68, 6, 98, 104, 1, 78], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 69, 7, 99, 102, 1, 41], ⟨578, true, (197691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 71, 99, 100, 106, 1, 81], ⟨456, true, (63131/500000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (63131/500000)⟩, ⟨578, true, (197691/1000000)⟩, ⟨457, true, (24827/200000)⟩, ⟨568, true, (7963/62500)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (54219/125000)⟩, ⟨357, false, (492351/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 72, 100, 101, 98, 36], ⟨689, true, (127423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [59, 1, 94, 96, 70, 64], ⟨56, false, (14687/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [60, 2, 95, 97, 59, 85], ⟨146, false, (61063/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [60, 28, 37, 98, 71, 65, 105], ⟨69, false, (648137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 29, 38, 99, 48, 94], ⟨346, true, (54963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 30, 39, 100, 60, 53], ⟨169, false, (99189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 38, 36, 101, 103, 95, 91], ⟨368, true, (30611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 87, 46, 34, 49, 88, 84], ⟨579, true, (97103/1000000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (97103/1000000)⟩, ⟨368, true, (30611/250000)⟩, ⟨169, false, (99189/200000)⟩, ⟨346, true, (54963/500000)⟩, ⟨69, false, (648137/1000000)⟩, ⟨146, false, (61063/100000)⟩, ⟨56, false, (14687/25000)⟩, ⟨689, true, (127423/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (97103/1000000)⟩, ⟨368, true, (30611/250000)⟩, ⟨169, false, (99189/200000)⟩, ⟨346, true, (54963/500000)⟩, ⟨69, false, (648137/1000000)⟩, ⟨146, false, (61063/100000)⟩, ⟨56, false, (14687/25000)⟩, ⟨689, true, (127423/1000000)⟩, ⟨456, true, (63131/500000)⟩, ⟨578, true, (197691/1000000)⟩, ⟨457, true, (24827/200000)⟩, ⟨378, false, (54219/125000)⟩, ⟨357, false, (492351/1000000)⟩, ⟨347, false, (154551/250000)⟩, ⟨79, true, (54097/500000)⟩, ⟨37, true, (36319/200000)⟩, ⟨179, true, (30549/250000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (22671/200000)⟩, ⟨357, true, (162157/1000000)⟩, ⟨13, true, (2183/20000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (280603/1000000)⟩, ⟨349, true, (328411/1000000)⟩, ⟨18, true, (304587/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨467, true, (94603/1000000)⟩, ⟨136, true, (69661/500000)⟩, ⟨789, true, (68899/500000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨489, true, (109129/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 30, 32, 33, 34, 36, 37, 40, 43, 44, 45, 46, 48, 49, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 72, 73, 74, 75, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 27, 64, 3, 19, 73, 33], ⟨126, true, (201917/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 53, 2, 65, 22, 80, 26], ⟨16, true, (35457/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [13, 54, 3, 66, 17, 78], ⟨67, true, (19751/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [14, 55, 4, 67, 27, 29, 34], ⟨469, true, (150841/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 56, 5, 68, 43, 38], ⟨568, false, (12121/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 60, 32, 64, 72, 33], ⟨137, true, (31729/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [8, 57, 22, 61, 28, 64, 37], ⟨478, true, (67309/500000)⟩⟩, ⟨.polynomial 39, [22, 21, 69], ⟨39, true, (382789/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (382789/1000000)⟩, ⟨478, true, (67309/500000)⟩, ⟨137, true, (31729/250000)⟩, ⟨568, false, (12121/31250)⟩, ⟨469, true, (150841/1000000)⟩, ⟨67, true, (19751/200000)⟩, ⟨16, true, (35457/250000)⟩, ⟨126, true, (201917/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [90, 89, 18], ⟨45, true, (62027/200000)⟩⟩, ⟨.polynomial 0, [55, 90, 18], ⟨78, false, (146451/250000)⟩⟩, ⟨.polynomial 41, [8, 87, 64], ⟨18, true, (81957/250000)⟩⟩, ⟨.polynomial 42, [8, 88, 63], ⟨78, true, (56951/200000)⟩⟩, ⟨.polynomial 43, [56, 84, 11], ⟨146, false, (290789/500000)⟩⟩, ⟨.polynomial 44, [16, 77, 40], ⟨347, true, (297529/1000000)⟩⟩, ⟨.polynomial 45, [17, 77, 10], ⟨349, true, (353767/1000000)⟩⟩, ⟨.polynomial 46, [43, 16, 69], ⟨138, true, (177383/500000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (177383/500000)⟩, ⟨349, true, (353767/1000000)⟩, ⟨347, true, (297529/1000000)⟩, ⟨146, false, (290789/500000)⟩, ⟨78, true, (56951/200000)⟩, ⟨18, true, (81957/250000)⟩, ⟨78, false, (146451/250000)⟩, ⟨45, true, (62027/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [10, 78, 32], ⟨139, true, (10691/31250)⟩⟩, ⟨.polynomial 48, [81, 18, 69], ⟨378, true, (77111/250000)⟩⟩, ⟨.polynomial 49, [19, 81, 25], ⟨389, true, (342867/1000000)⟩⟩, ⟨.polynomial 50, [78, 12, 72], ⟨148, true, (160309/500000)⟩⟩, ⟨.polynomial 51, [77, 29, 73], ⟨158, true, (383691/1000000)⟩⟩, ⟨.polynomial 52, [76, 37, 72], ⟨169, true, (77049/250000)⟩⟩, ⟨.polynomial 53, [75, 38, 51], ⟨189, true, (176497/500000)⟩⟩, ⟨.polynomial 54, [103, 101, 53, 12, 68], ⟨15, true, (57121/500000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (57121/500000)⟩, ⟨189, true, (176497/500000)⟩, ⟨169, true, (77049/250000)⟩, ⟨158, true, (383691/1000000)⟩, ⟨148, true, (160309/500000)⟩, ⟨389, true, (342867/1000000)⟩, ⟨378, true, (77111/250000)⟩, ⟨139, true, (10691/31250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [105, 99, 54, 12, 70], ⟨79, true, (108907/1000000)⟩⟩, ⟨.polynomial 5, [44, 91, 99, 92, 63], ⟨234, true, (114387/1000000)⟩⟩, ⟨.polynomial 6, [0, 49, 98, 93, 70], ⟨346, true, (6891/62500)⟩⟩, ⟨.polynomial 55, [88, 59, 87, 7, 45], ⟨489, true, (13177/100000)⟩⟩, ⟨.polynomial 56, [19, 84, 4, 88, 46], ⟨59, true, (128977/1000000)⟩⟩, ⟨.polynomial 8, [97, 85, 94, 89, 47], ⟨359, true, (40023/200000)⟩⟩, ⟨.polynomial 57, [91, 86, 90, 9, 48], ⟨589, true, (36219/250000)⟩⟩, ⟨.polynomial 58, [104, 86, 30, 90, 18], ⟨127, true, (28653/200000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (28653/200000)⟩, ⟨589, true, (36219/250000)⟩, ⟨359, true, (40023/200000)⟩, ⟨59, true, (128977/1000000)⟩, ⟨489, true, (13177/100000)⟩, ⟨346, true, (6891/62500)⟩, ⟨234, true, (114387/1000000)⟩, ⟨79, true, (108907/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨127, true, (28653/200000)⟩, ⟨589, true, (36219/250000)⟩, ⟨359, true, (40023/200000)⟩, ⟨59, true, (128977/1000000)⟩, ⟨489, true, (13177/100000)⟩, ⟨346, true, (6891/62500)⟩, ⟨234, true, (114387/1000000)⟩, ⟨79, true, (108907/1000000)⟩, ⟨15, true, (57121/500000)⟩, ⟨189, true, (176497/500000)⟩, ⟨169, true, (77049/250000)⟩, ⟨148, true, (160309/500000)⟩, ⟨389, true, (342867/1000000)⟩, ⟨378, true, (77111/250000)⟩, ⟨139, true, (10691/31250)⟩, ⟨138, true, (177383/500000)⟩, ⟨349, true, (353767/1000000)⟩, ⟨347, true, (297529/1000000)⟩, ⟨146, false, (290789/500000)⟩, ⟨78, true, (56951/200000)⟩, ⟨18, true, (81957/250000)⟩, ⟨78, false, (146451/250000)⟩, ⟨45, true, (62027/200000)⟩, ⟨39, true, (382789/1000000)⟩, ⟨568, false, (12121/31250)⟩, ⟨126, true, (201917/1000000)⟩, ⟨579, true, (97103/1000000)⟩, ⟨368, true, (30611/250000)⟩, ⟨69, false, (648137/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨456, true, (63131/500000)⟩, ⟨578, true, (197691/1000000)⟩, ⟨357, false, (492351/1000000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (22671/200000)⟩, ⟨357, true, (162157/1000000)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 31, 32, 33, 36, 38, 40, 41, 44, 49, 50, 51, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [78, 54, 75, 31, 21], ⟨568, true, (141561/1000000)⟩⟩, ⟨.polynomial 60, [56, 82, 14, 9, 16, 80, 49], ⟨137, true, (33651/250000)⟩⟩, ⟨.polynomial 14, [15, 5, 14, 81, 65, 80, 53], ⟨789, true, (38851/250000)⟩⟩, ⟨.polynomial 15, [13, 9, 67, 75, 17, 74, 48], ⟨136, true, (150157/1000000)⟩⟩, ⟨.polynomial 18, [60, 27, 79, 18, 24, 68, 42], ⟨16, true, (4661/31250)⟩⟩, ⟨.polynomial 61, [59, 28, 24, 69, 80, 68, 43], ⟨67, true, (21551/200000)⟩⟩, ⟨.polynomial 19, [66, 18, 61, 22, 17, 69, 45], ⟨478, true, (137107/1000000)⟩⟩, ⟨.polynomial 62, [27, 33, 16, 86, 83, 38, 54], ⟨157, true, (23687/250000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (23687/250000)⟩, ⟨478, true, (137107/1000000)⟩, ⟨67, true, (21551/200000)⟩, ⟨16, true, (4661/31250)⟩, ⟨136, true, (150157/1000000)⟩, ⟨789, true, (38851/250000)⟩, ⟨137, true, (33651/250000)⟩, ⟨568, true, (141561/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [13, 63, 73, 19, 25, 64, 48], ⟨467, true, (103201/1000000)⟩⟩, ⟨.polynomial 22, [87, 62, 10, 3, 12, 63, 56], ⟨567, true, (26283/250000)⟩⟩, ⟨.polynomial 23, [16, 67, 82, 75, 45, 1, 52], ⟨267, true, (1239/12500)⟩⟩, ⟨.polynomial 63, [92, 65, 47, 86, 90, 38, 35], ⟨37, true, (196501/1000000)⟩⟩, ⟨.polynomial 27, [7, 87, 68], ⟨18, true, (20947/62500)⟩⟩, ⟨.polynomial 64, [7, 88, 67], ⟨78, true, (58751/200000)⟩⟩, ⟨.polynomial 28, [19, 79, 5], ⟨347, true, (306457/1000000)⟩⟩, ⟨.polynomial 30, [75, 6, 72], ⟨146, true, (289201/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (289201/1000000)⟩, ⟨347, true, (306457/1000000)⟩, ⟨78, true, (58751/200000)⟩, ⟨18, true, (20947/62500)⟩, ⟨37, true, (196501/1000000)⟩, ⟨267, true, (1239/12500)⟩, ⟨567, true, (26283/250000)⟩, ⟨467, true, (103201/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [76, 9, 71], ⟨148, true, (323107/1000000)⟩⟩, ⟨.polynomial 33, [4, 57], ⟨13, true, (120103/1000000)⟩⟩, ⟨.polynomial 35, [31, 50], ⟨358, true, (31999/200000)⟩⟩, ⟨.polynomial 65, [32, 60], ⟨357, true, (5257/31250)⟩⟩, ⟨.polynomial 66, [30, 38], ⟨149, true, (26597/200000)⟩⟩, ⟨.polynomial 37, [27], ⟨123, true, (114387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 85, 29, 10, 100, 3, 23], ⟨578, true, (103841/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 13, 17, 102, 99, 81, 33], ⟨179, true, (63533/500000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (63533/500000)⟩, ⟨578, true, (103841/500000)⟩, ⟨123, true, (114387/1000000)⟩, ⟨149, true, (26597/200000)⟩, ⟨357, true, (5257/31250)⟩, ⟨358, true, (31999/200000)⟩, ⟨13, true, (120103/1000000)⟩, ⟨148, true, (323107/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [72, 1, 10, 103, 72], ⟨78, false, (575813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [73, 2, 11, 104, 28, 99], ⟨79, true, (58431/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [74, 3, 12, 105, 78, 69, 92], ⟨347, false, (611993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 4, 13, 106, 77, 68], ⟨378, false, (54153/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [76, 5, 14, 107, 76], ⟨578, false, (24487/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 82, 3, 23, 51, 59, 90], ⟨457, true, (130153/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [58, 83, 4, 24, 108, 29, 31], ⟨578, true, (11069/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 85, 106, 25, 53, 1, 93], ⟨456, true, (13407/100000)⟩⟩]
def state15 : List Endpoint := [⟨456, true, (13407/100000)⟩, ⟨578, true, (11069/50000)⟩, ⟨457, true, (130153/1000000)⟩, ⟨578, false, (24487/50000)⟩, ⟨378, false, (54153/125000)⟩, ⟨347, false, (611993/1000000)⟩, ⟨79, true, (58431/500000)⟩, ⟨78, false, (575813/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨456, true, (13407/100000)⟩, ⟨578, true, (11069/50000)⟩, ⟨578, false, (24487/50000)⟩, ⟨378, false, (54153/125000)⟩, ⟨347, false, (611993/1000000)⟩, ⟨79, true, (58431/500000)⟩, ⟨78, false, (575813/1000000)⟩, ⟨179, true, (63533/500000)⟩, ⟨123, true, (114387/1000000)⟩, ⟨149, true, (26597/200000)⟩, ⟨357, true, (5257/31250)⟩, ⟨13, true, (120103/1000000)⟩, ⟨148, true, (323107/1000000)⟩, ⟨146, true, (289201/1000000)⟩, ⟨347, true, (306457/1000000)⟩, ⟨78, true, (58751/200000)⟩, ⟨18, true, (20947/62500)⟩, ⟨37, true, (196501/1000000)⟩, ⟨267, true, (1239/12500)⟩, ⟨467, true, (103201/1000000)⟩, ⟨157, true, (23687/250000)⟩, ⟨67, true, (21551/200000)⟩, ⟨136, true, (150157/1000000)⟩, ⟨789, true, (38851/250000)⟩, ⟨137, true, (33651/250000)⟩, ⟨127, true, (28653/200000)⟩, ⟨359, true, (40023/200000)⟩, ⟨59, true, (128977/1000000)⟩, ⟨489, true, (13177/100000)⟩, ⟨234, true, (114387/1000000)⟩, ⟨378, true, (77111/250000)⟩, ⟨146, false, (290789/500000)⟩, ⟨45, true, (62027/200000)⟩, ⟨126, true, (201917/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 34, 35, 36, 38, 45, 50, 54, 57, 61, 65, 66, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 52, 73, 21, 72, 23], ⟨689, true, (137187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [47, 24, 6, 16, 33, 61, 60], ⟨457, true, (65749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [47, 15, 35, 71, 31, 67], ⟨346, true, (55689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 16, 36, 72, 46, 40], ⟨169, false, (9781/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 23, 22, 73, 75, 68, 34], ⟨368, true, (25421/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 63, 29, 19, 31, 64, 61], ⟨579, true, (20873/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 25, 69, 3, 14, 76, 31], ⟨126, true, (103861/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [10, 59, 2, 70, 18, 82, 23], ⟨16, true, (377/2500)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (377/2500)⟩, ⟨126, true, (103861/500000)⟩, ⟨579, true, (20873/200000)⟩, ⟨368, true, (25421/200000)⟩, ⟨169, false, (9781/20000)⟩, ⟨346, true, (55689/500000)⟩, ⟨457, true, (65749/500000)⟩, ⟨689, true, (137187/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 60, 3, 71, 48, 10], ⟨568, false, (37931/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [40, 64, 28, 67, 74, 31], ⟨137, true, (33747/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 61, 17, 65, 22, 67, 38], ⟨478, true, (14413/100000)⟩⟩, ⟨.polynomial 39, [28, 16, 72], ⟨39, true, (406363/1000000)⟩⟩, ⟨.polynomial 40, [90, 89, 10], ⟨45, true, (158749/500000)⟩⟩, ⟨.polynomial 0, [60, 90, 14], ⟨78, false, (112423/200000)⟩⟩, ⟨.polynomial 41, [6, 87, 68], ⟨18, true, (421/1250)⟩⟩, ⟨.polynomial 67, [84, 82, 15], ⟨245, true, (32007/100000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (32007/100000)⟩, ⟨18, true, (421/1250)⟩, ⟨78, false, (112423/200000)⟩, ⟨45, true, (158749/500000)⟩, ⟨39, true, (406363/1000000)⟩, ⟨478, true, (14413/100000)⟩, ⟨137, true, (33747/250000)⟩, ⟨568, false, (37931/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [61, 85, 9], ⟨146, false, (575773/1000000)⟩⟩, ⟨.polynomial 44, [14, 80, 36], ⟨347, true, (307579/1000000)⟩⟩, ⟨.polynomial 46, [40, 13, 72], ⟨138, true, (185131/500000)⟩⟩, ⟨.polynomial 47, [9, 80, 26], ⟨139, true, (177527/500000)⟩⟩, ⟨.polynomial 48, [83, 15, 72], ⟨378, true, (62621/200000)⟩⟩, ⟨.polynomial 49, [16, 83, 20], ⟨389, true, (89323/250000)⟩⟩, ⟨.polynomial 50, [80, 11, 75], ⟨148, true, (33013/100000)⟩⟩, ⟨.polynomial 51, [43, 24, 76], ⟨158, true, (51141/125000)⟩⟩]
def state18 : List Endpoint := [⟨158, true, (51141/125000)⟩, ⟨148, true, (33013/100000)⟩, ⟨389, true, (89323/250000)⟩, ⟨378, true, (62621/200000)⟩, ⟨139, true, (177527/500000)⟩, ⟨138, true, (185131/500000)⟩, ⟨347, true, (307579/1000000)⟩, ⟨146, false, (575773/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨158, true, (51141/125000)⟩, ⟨148, true, (33013/100000)⟩, ⟨389, true, (89323/250000)⟩, ⟨378, true, (62621/200000)⟩, ⟨139, true, (177527/500000)⟩, ⟨138, true, (185131/500000)⟩, ⟨347, true, (307579/1000000)⟩, ⟨146, false, (575773/1000000)⟩, ⟨245, true, (32007/100000)⟩, ⟨18, true, (421/1250)⟩, ⟨78, false, (112423/200000)⟩, ⟨45, true, (158749/500000)⟩, ⟨39, true, (406363/1000000)⟩, ⟨568, false, (37931/100000)⟩, ⟨126, true, (103861/500000)⟩, ⟨579, true, (20873/200000)⟩, ⟨368, true, (25421/200000)⟩, ⟨456, true, (13407/100000)⟩, ⟨578, true, (11069/50000)⟩, ⟨179, true, (63533/500000)⟩, ⟨123, true, (114387/1000000)⟩, ⟨149, true, (26597/200000)⟩, ⟨357, true, (5257/31250)⟩, ⟨146, true, (289201/1000000)⟩, ⟨78, true, (58751/200000)⟩, ⟨789, true, (38851/250000)⟩, ⟨59, true, (128977/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 24, 25, 31, 32, 33, 34, 37, 39, 47, 51, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [48, 19, 44], ⟨169, true, (156533/500000)⟩⟩, ⟨.polynomial 53, [47, 20, 26], ⟨189, true, (37547/100000)⟩⟩, ⟨.polynomial 54, [70, 69, 28, 11, 41], ⟨15, true, (123197/1000000)⟩⟩, ⟨.polynomial 5, [23, 60, 67, 61, 35], ⟨234, true, (114533/1000000)⟩⟩, ⟨.polynomial 6, [0, 27, 66, 62, 42], ⟨346, true, (55713/500000)⟩⟩, ⟨.polynomial 55, [58, 26, 57, 6, 34], ⟨489, true, (563/4000)⟩⟩, ⟨.polynomial 56, [17, 55, 3, 58, 35], ⟨59, true, (8371/62500)⟩⟩, ⟨.polynomial 68, [15, 56, 68, 59, 36], ⟨259, true, (201703/1000000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (201703/1000000)⟩, ⟨59, true, (8371/62500)⟩, ⟨489, true, (563/4000)⟩, ⟨346, true, (55713/500000)⟩, ⟨234, true, (114533/1000000)⟩, ⟨15, true, (123197/1000000)⟩, ⟨189, true, (37547/100000)⟩, ⟨169, true, (156533/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [61, 57, 60, 8, 37], ⟨589, true, (152607/1000000)⟩⟩, ⟨.polynomial 58, [72, 57, 23, 60, 16], ⟨127, true, (145647/1000000)⟩⟩, ⟨.polynomial 59, [78, 55, 76, 28, 20], ⟨568, true, (75723/500000)⟩⟩, ⟨.polynomial 69, [77, 36, 76, 56, 21], ⟨689, true, (14053/100000)⟩⟩, ⟨.polynomial 60, [58, 83, 15, 9, 17, 81, 52], ⟨137, true, (28011/200000)⟩⟩, ⟨.polynomial 14, [16, 6, 15, 82, 67, 81, 55], ⟨789, true, (4981/31250)⟩⟩, ⟨.polynomial 15, [13, 10, 69, 77, 18, 76, 51], ⟨136, true, (76109/500000)⟩⟩, ⟨.polynomial 18, [62, 27, 81, 19, 24, 70, 46], ⟨16, true, (155597/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (155597/1000000)⟩, ⟨136, true, (76109/500000)⟩, ⟨789, true, (4981/31250)⟩, ⟨137, true, (28011/200000)⟩, ⟨689, true, (14053/100000)⟩, ⟨568, true, (75723/500000)⟩, ⟨127, true, (145647/1000000)⟩, ⟨589, true, (152607/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [61, 28, 40, 71, 82, 70, 47], ⟨67, true, (11237/100000)⟩⟩, ⟨.polynomial 62, [26, 32, 15, 86, 84, 35, 56], ⟨157, true, (103431/1000000)⟩⟩, ⟨.polynomial 20, [13, 64, 74, 19, 24, 65, 50], ⟨467, true, (53069/500000)⟩⟩, ⟨.polynomial 22, [87, 63, 10, 2, 12, 64, 58], ⟨567, true, (26853/250000)⟩⟩, ⟨.polynomial 23, [16, 68, 83, 76, 40, 1, 54], ⟨267, true, (2491/25000)⟩⟩, ⟨.polynomial 63, [92, 66, 43, 87, 90, 37, 34], ⟨37, true, (203567/1000000)⟩⟩, ⟨.polynomial 27, [6, 88, 69], ⟨18, true, (341597/1000000)⟩⟩, ⟨.polynomial 64, [6, 89, 68], ⟨78, true, (29837/100000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (29837/100000)⟩, ⟨18, true, (341597/1000000)⟩, ⟨37, true, (203567/1000000)⟩, ⟨267, true, (2491/25000)⟩, ⟨567, true, (26853/250000)⟩, ⟨467, true, (53069/500000)⟩, ⟨157, true, (103431/1000000)⟩, ⟨67, true, (11237/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [90, 63, 12], ⟨69, false, (128593/200000)⟩⟩, ⟨.polynomial 71, [87, 4, 6], ⟨247, true, (149389/500000)⟩⟩, ⟨.polynomial 30, [77, 7, 74], ⟨146, true, (146069/500000)⟩⟩, ⟨.polynomial 65, [30, 60], ⟨357, true, (85383/500000)⟩⟩, ⟨.polynomial 66, [27, 35], ⟨149, true, (136863/1000000)⟩⟩, ⟨.polynomial 37, [25], ⟨123, true, (114533/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 10, 13, 99, 97, 79, 29], ⟨179, true, (127837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [71, 49, 7, 100, 24, 96], ⟨79, true, (11923/100000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (11923/100000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨123, true, (114533/1000000)⟩, ⟨149, true, (136863/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨146, true, (146069/500000)⟩, ⟨247, true, (149389/500000)⟩, ⟨69, false, (128593/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [72, 50, 8, 101, 75, 67, 89], ⟨347, false, (12201/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 51, 9, 102, 74, 66], ⟨378, false, (433059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [74, 52, 10, 103, 74], ⟨578, false, (3881/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 79, 3, 18, 46, 52, 87], ⟨457, true, (133087/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 80, 4, 19, 104, 25, 27], ⟨578, true, (1841/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [47, 82, 103, 20, 48, 1, 90], ⟨456, true, (68387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [48, 83, 104, 21, 103, 24], ⟨689, true, (14119/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [78, 25, 7, 15, 50, 92, 91], ⟨457, true, (5353/40000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (5353/40000)⟩, ⟨689, true, (14119/100000)⟩, ⟨456, true, (68387/500000)⟩, ⟨578, true, (1841/8000)⟩, ⟨457, true, (133087/1000000)⟩, ⟨578, false, (3881/8000)⟩, ⟨378, false, (433059/1000000)⟩, ⟨347, false, (12201/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨457, true, (5353/40000)⟩, ⟨689, true, (14119/100000)⟩, ⟨456, true, (68387/500000)⟩, ⟨578, true, (1841/8000)⟩, ⟨578, false, (3881/8000)⟩, ⟨378, false, (433059/1000000)⟩, ⟨347, false, (12201/20000)⟩, ⟨79, true, (11923/100000)⟩, ⟨179, true, (127837/1000000)⟩, ⟨123, true, (114533/1000000)⟩, ⟨149, true, (136863/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨146, true, (146069/500000)⟩, ⟨247, true, (149389/500000)⟩, ⟨78, true, (29837/100000)⟩, ⟨18, true, (341597/1000000)⟩, ⟨37, true, (203567/1000000)⟩, ⟨267, true, (2491/25000)⟩, ⟨467, true, (53069/500000)⟩, ⟨157, true, (103431/1000000)⟩, ⟨136, true, (76109/500000)⟩, ⟨789, true, (4981/31250)⟩, ⟨137, true, (28011/200000)⟩, ⟨127, true, (145647/1000000)⟩, ⟨259, true, (201703/1000000)⟩, ⟨59, true, (8371/62500)⟩, ⟨489, true, (563/4000)⟩, ⟨234, true, (114533/1000000)⟩, ⟨148, true, (33013/100000)⟩, ⟨378, true, (62621/200000)⟩, ⟨126, true, (103861/500000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 26, 27, 30, 32, 33, 34, 36, 41, 43, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [42, 12, 30, 66, 27, 62], ⟨346, true, (11181/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [43, 13, 31, 67, 41, 35], ⟨169, false, (244159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 57, 25, 15, 26, 58, 55], ⟨579, true, (104533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [35, 21, 20, 69, 71, 64, 32], ⟨368, true, (127843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 22, 64, 3, 13, 71, 27], ⟨126, true, (208573/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 54, 1, 65, 42, 9], ⟨568, false, (75327/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [4, 54, 14, 58, 34, 60, 32], ⟨478, true, (29451/200000)⟩⟩, ⟨.polynomial 39, [23, 14, 65], ⟨39, true, (415797/1000000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (415797/1000000)⟩, ⟨478, true, (29451/200000)⟩, ⟨568, false, (75327/200000)⟩, ⟨126, true, (208573/1000000)⟩, ⟨368, true, (127843/1000000)⟩, ⟨579, true, (104533/1000000)⟩, ⟨169, false, (244159/500000)⟩, ⟨346, true, (11181/100000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [82, 81, 8], ⟨45, true, (12793/40000)⟩⟩, ⟨.polynomial 0, [53, 82, 12], ⟨78, false, (55337/100000)⟩⟩, ⟨.polynomial 67, [76, 74, 12], ⟨245, true, (161387/500000)⟩⟩, ⟨.polynomial 43, [53, 77, 6], ⟨146, false, (287461/500000)⟩⟩, ⟨.polynomial 44, [11, 72, 30], ⟨347, true, (77737/250000)⟩⟩, ⟨.polynomial 46, [33, 9, 64], ⟨138, true, (373061/1000000)⟩⟩, ⟨.polynomial 47, [36, 72, 22], ⟨139, true, (90223/250000)⟩⟩, ⟨.polynomial 48, [75, 11, 64], ⟨378, true, (313843/1000000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (313843/1000000)⟩, ⟨139, true, (90223/250000)⟩, ⟨138, true, (373061/1000000)⟩, ⟨347, true, (77737/250000)⟩, ⟨146, false, (287461/500000)⟩, ⟨245, true, (161387/500000)⟩, ⟨78, false, (55337/100000)⟩, ⟨45, true, (12793/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [12, 75, 17], ⟨389, true, (362033/1000000)⟩⟩, ⟨.polynomial 50, [72, 10, 67], ⟨148, true, (66651/200000)⟩⟩, ⟨.polynomial 51, [37, 21, 68], ⟨158, true, (106639/250000)⟩⟩, ⟨.polynomial 52, [71, 27, 67], ⟨169, true, (313837/1000000)⟩⟩, ⟨.polynomial 53, [70, 28, 41], ⟨189, true, (380229/1000000)⟩⟩, ⟨.polynomial 54, [93, 92, 46, 36, 64], ⟨15, true, (25167/200000)⟩⟩, ⟨.polynomial 5, [31, 83, 90, 84, 58], ⟨234, true, (57277/500000)⟩⟩, ⟨.polynomial 6, [0, 35, 89, 85, 65], ⟨346, true, (111817/1000000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (111817/1000000)⟩, ⟨234, true, (57277/500000)⟩, ⟨15, true, (25167/200000)⟩, ⟨189, true, (380229/1000000)⟩, ⟨169, true, (313837/1000000)⟩, ⟨158, true, (106639/250000)⟩, ⟨148, true, (66651/200000)⟩, ⟨389, true, (362033/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [13, 34, 91, 80, 65], ⟨145, true, (124037/1000000)⟩⟩, ⟨.polynomial 55, [82, 35, 81, 7, 58], ⟨489, true, (142879/1000000)⟩⟩, ⟨.polynomial 56, [17, 79, 4, 82, 59], ⟨59, true, (27089/200000)⟩⟩, ⟨.polynomial 68, [16, 80, 92, 83, 60], ⟨259, true, (50631/250000)⟩⟩, ⟨.polynomial 57, [85, 81, 84, 9, 61], ⟨589, true, (9869/62500)⟩⟩, ⟨.polynomial 58, [96, 81, 24, 84, 17], ⟨127, true, (146001/1000000)⟩⟩, ⟨.polynomial 59, [102, 79, 100, 33, 20], ⟨568, true, (155309/1000000)⟩⟩, ⟨.polynomial 69, [101, 52, 100, 80, 21], ⟨689, true, (71711/500000)⟩⟩]
def state27 : List Endpoint := [⟨689, true, (71711/500000)⟩, ⟨568, true, (155309/1000000)⟩, ⟨127, true, (146001/1000000)⟩, ⟨589, true, (9869/62500)⟩, ⟨259, true, (50631/250000)⟩, ⟨59, true, (27089/200000)⟩, ⟨489, true, (142879/1000000)⟩, ⟨145, true, (124037/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [82, 107, 16, 10, 18, 105, 76], ⟨137, true, (707/5000)⟩⟩, ⟨.polynomial 14, [17, 6, 16, 106, 91, 105, 79], ⟨789, true, (40137/250000)⟩⟩, ⟨.polynomial 15, [14, 11, 93, 101, 19, 100, 75], ⟨136, true, (30589/200000)⟩⟩, ⟨.polynomial 18, [86, 27, 105, 20, 50, 94, 70], ⟨16, true, (3961/25000)⟩⟩, ⟨.polynomial 61, [85, 28, 50, 95, 106, 94, 71], ⟨67, true, (2859/25000)⟩⟩, ⟨.polynomial 62, [52, 34, 16, 110, 108, 40, 80], ⟨157, true, (105501/1000000)⟩⟩, ⟨.polynomial 20, [14, 88, 98, 20, 25, 89, 74], ⟨467, true, (53557/500000)⟩⟩, ⟨.polynomial 22, [111, 87, 10, 2, 12, 88, 82], ⟨567, true, (10861/100000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (10861/100000)⟩, ⟨467, true, (53557/500000)⟩, ⟨157, true, (105501/1000000)⟩, ⟨67, true, (2859/25000)⟩, ⟨16, true, (3961/25000)⟩, ⟨136, true, (30589/200000)⟩, ⟨789, true, (40137/250000)⟩, ⟨137, true, (707/5000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨567, true, (10861/100000)⟩, ⟨467, true, (53557/500000)⟩, ⟨157, true, (105501/1000000)⟩, ⟨67, true, (2859/25000)⟩, ⟨16, true, (3961/25000)⟩, ⟨136, true, (30589/200000)⟩, ⟨789, true, (40137/250000)⟩, ⟨137, true, (707/5000)⟩, ⟨689, true, (71711/500000)⟩, ⟨568, true, (155309/1000000)⟩, ⟨127, true, (146001/1000000)⟩, ⟨589, true, (9869/62500)⟩, ⟨259, true, (50631/250000)⟩, ⟨59, true, (27089/200000)⟩, ⟨489, true, (142879/1000000)⟩, ⟨145, true, (124037/1000000)⟩, ⟨234, true, (57277/500000)⟩, ⟨169, true, (313837/1000000)⟩, ⟨148, true, (66651/200000)⟩, ⟨378, true, (313843/1000000)⟩, ⟨146, false, (287461/500000)⟩, ⟨78, false, (55337/100000)⟩, ⟨45, true, (12793/40000)⟩, ⟨568, false, (75327/200000)⟩, ⟨126, true, (208573/1000000)⟩, ⟨368, true, (127843/1000000)⟩, ⟨456, true, (68387/500000)⟩, ⟨578, true, (1841/8000)⟩, ⟨123, true, (114533/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 24, 28, 30, 31, 34, 35, 36, 42, 43, 49, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [16, 51, 65, 59, 28, 1, 37], ⟨267, true, (24947/250000)⟩⟩, ⟨.polynomial 63, [74, 49, 30, 69, 72, 26, 24], ⟨37, true, (102911/500000)⟩⟩, ⟨.polynomial 27, [6, 70, 52], ⟨18, true, (8611/25000)⟩⟩, ⟨.polynomial 64, [6, 71, 51], ⟨78, true, (7509/25000)⟩⟩, ⟨.polynomial 70, [72, 46, 12], ⟨69, false, (640073/1000000)⟩⟩, ⟨.polynomial 71, [69, 4, 6], ⟨247, true, (149951/500000)⟩⟩, ⟨.polynomial 30, [60, 7, 57], ⟨146, true, (146557/500000)⟩⟩, ⟨.polynomial 65, [26, 43], ⟨357, true, (5349/31250)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (5349/31250)⟩, ⟨146, true, (146557/500000)⟩, ⟨247, true, (149951/500000)⟩, ⟨69, false, (640073/1000000)⟩, ⟨78, true, (7509/25000)⟩, ⟨18, true, (8611/25000)⟩, ⟨37, true, (102911/500000)⟩, ⟨267, true, (24947/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [25, 28], ⟨149, true, (137461/1000000)⟩⟩, ⟨.polynomial 37, [25], ⟨123, true, (57277/500000)⟩⟩, ⟨.polynomial 38, [25], ⟨134, false, (875963/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 11, 14, 82, 80, 63, 28], ⟨179, true, (127959/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [55, 39, 8, 83, 25, 79], ⟨79, true, (120051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [56, 40, 9, 84, 59, 51, 73], ⟨347, false, (609213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [57, 41, 10, 85, 58, 50], ⟨378, false, (108247/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [58, 42, 11, 86, 58], ⟨578, false, (96627/200000)⟩⟩]
def state30 : List Endpoint := [⟨578, false, (96627/200000)⟩, ⟨378, false, (108247/250000)⟩, ⟨347, false, (609213/1000000)⟩, ⟨79, true, (120051/1000000)⟩, ⟨179, true, (127959/1000000)⟩, ⟨134, false, (875963/1000000)⟩, ⟨123, true, (57277/500000)⟩, ⟨149, true, (137461/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 63, 3, 19, 38, 42, 71], ⟨457, true, (67083/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 64, 4, 20, 87, 26, 28], ⟨578, true, (117021/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 66, 86, 21, 40, 1, 74], ⟨456, true, (69019/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [40, 67, 87, 22, 86, 25], ⟨689, true, (2244/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [62, 26, 7, 16, 42, 76, 75], ⟨457, true, (134547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 14, 45, 85, 37, 82], ⟨346, true, (22389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [63, 15, 46, 86, 61, 55], ⟨169, false, (48821/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 77, 33, 17, 35, 78, 75], ⟨579, true, (5231/50000)⟩⟩]
def state31 : List Endpoint := [⟨579, true, (5231/50000)⟩, ⟨169, false, (48821/100000)⟩, ⟨346, true, (22389/200000)⟩, ⟨457, true, (134547/1000000)⟩, ⟨689, true, (2244/15625)⟩, ⟨456, true, (69019/500000)⟩, ⟨578, true, (117021/500000)⟩, ⟨457, true, (67083/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [55, 25, 23, 88, 90, 84, 43], ⟨368, true, (3199/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 26, 84, 3, 15, 90, 35], ⟨126, true, (52197/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 74, 1, 85, 62, 10], ⟨568, false, (187741/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [47, 78, 28, 81, 92, 1], ⟨127, true, (29207/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 75, 16, 79, 46, 81, 42], ⟨478, true, (37067/250000)⟩⟩, ⟨.polynomial 39, [27, 16, 86], ⟨39, true, (418873/1000000)⟩⟩, ⟨.polynomial 40, [102, 101, 9], ⟨45, true, (320547/1000000)⟩⟩, ⟨.polynomial 0, [74, 102, 13], ⟨78, false, (549453/1000000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (549453/1000000)⟩, ⟨45, true, (320547/1000000)⟩, ⟨39, true, (418873/1000000)⟩, ⟨478, true, (37067/250000)⟩, ⟨127, true, (29207/200000)⟩, ⟨568, false, (187741/500000)⟩, ⟨126, true, (52197/250000)⟩, ⟨368, true, (3199/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨78, false, (549453/1000000)⟩, ⟨45, true, (320547/1000000)⟩, ⟨39, true, (418873/1000000)⟩, ⟨478, true, (37067/250000)⟩, ⟨127, true, (29207/200000)⟩, ⟨568, false, (187741/500000)⟩, ⟨126, true, (52197/250000)⟩, ⟨368, true, (3199/25000)⟩, ⟨579, true, (5231/50000)⟩, ⟨346, true, (22389/200000)⟩, ⟨689, true, (2244/15625)⟩, ⟨456, true, (69019/500000)⟩, ⟨578, true, (117021/500000)⟩, ⟨179, true, (127959/1000000)⟩, ⟨134, false, (875963/1000000)⟩, ⟨123, true, (57277/500000)⟩, ⟨149, true, (137461/1000000)⟩, ⟨357, true, (5349/31250)⟩, ⟨146, true, (146557/500000)⟩, ⟨78, true, (7509/25000)⟩, ⟨18, true, (8611/25000)⟩, ⟨467, true, (53557/500000)⟩, ⟨157, true, (105501/1000000)⟩, ⟨136, true, (30589/200000)⟩, ⟨789, true, (40137/250000)⟩, ⟨137, true, (707/5000)⟩, ⟨59, true, (27089/200000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 20, 21, 22, 23, 24, 25, 28, 29, 33, 34, 37, 38, 39, 45, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [60, 59, 11], ⟨245, true, (162019/500000)⟩⟩, ⟨.polynomial 43, [38, 61, 7], ⟨146, false, (574707/1000000)⟩⟩, ⟨.polynomial 73, [60, 6, 24], ⟨125, true, (43067/125000)⟩⟩, ⟨.polynomial 44, [12, 58, 24], ⟨347, true, (312059/1000000)⟩⟩, ⟨.polynomial 46, [27, 11, 50], ⟨138, true, (74781/200000)⟩⟩, ⟨.polynomial 47, [30, 58, 18], ⟨139, true, (362359/1000000)⟩⟩, ⟨.polynomial 48, [61, 13, 50], ⟨378, true, (7849/25000)⟩⟩, ⟨.polynomial 49, [14, 61, 17], ⟨389, true, (11393/31250)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (11393/31250)⟩, ⟨378, true, (7849/25000)⟩, ⟨139, true, (362359/1000000)⟩, ⟨138, true, (74781/200000)⟩, ⟨347, true, (312059/1000000)⟩, ⟨125, true, (43067/125000)⟩, ⟨146, false, (574707/1000000)⟩, ⟨245, true, (162019/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [58, 11, 53], ⟨148, true, (83567/250000)⟩⟩, ⟨.polynomial 51, [31, 21, 54], ⟨158, true, (432543/1000000)⟩⟩, ⟨.polynomial 52, [57, 23, 53], ⟨169, true, (313959/1000000)⟩⟩, ⟨.polynomial 53, [56, 24, 35], ⟨189, true, (381507/1000000)⟩⟩, ⟨.polynomial 54, [78, 77, 38, 32, 50], ⟨15, true, (126863/1000000)⟩⟩, ⟨.polynomial 5, [28, 69, 75, 70, 45], ⟨234, true, (114557/1000000)⟩⟩, ⟨.polynomial 6, [0, 32, 74, 71, 51], ⟨346, true, (55973/500000)⟩⟩, ⟨.polynomial 72, [14, 31, 76, 66, 51], ⟨145, true, (24891/200000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (24891/200000)⟩, ⟨346, true, (55973/500000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨15, true, (126863/1000000)⟩, ⟨189, true, (381507/1000000)⟩, ⟨169, true, (313959/1000000)⟩, ⟨158, true, (432543/1000000)⟩, ⟨148, true, (83567/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [68, 32, 67, 7, 45], ⟨489, true, (17921/125000)⟩⟩, ⟨.polynomial 56, [18, 65, 4, 68, 46], ⟨59, true, (135977/1000000)⟩⟩, ⟨.polynomial 68, [17, 66, 15, 69, 47], ⟨259, true, (101597/500000)⟩⟩, ⟨.polynomial 57, [71, 67, 70, 9, 48], ⟨589, true, (159723/1000000)⟩⟩, ⟨.polynomial 58, [81, 67, 26, 70, 18], ⟨127, true, (14609/100000)⟩⟩, ⟨.polynomial 59, [87, 65, 85, 33, 21], ⟨568, true, (157079/1000000)⟩⟩, ⟨.polynomial 69, [86, 46, 85, 66, 22], ⟨689, true, (452/3125)⟩⟩, ⟨.polynomial 60, [68, 92, 16, 10, 18, 90, 62], ⟨137, true, (70937/500000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (70937/500000)⟩, ⟨689, true, (452/3125)⟩, ⟨568, true, (157079/1000000)⟩, ⟨127, true, (14609/100000)⟩, ⟨589, true, (159723/1000000)⟩, ⟨259, true, (101597/500000)⟩, ⟨59, true, (135977/1000000)⟩, ⟨489, true, (17921/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [17, 6, 16, 91, 77, 90, 65], ⟨789, true, (80513/500000)⟩⟩, ⟨.polynomial 15, [14, 11, 79, 86, 19, 85, 61], ⟨136, true, (76559/500000)⟩⟩, ⟨.polynomial 18, [72, 28, 90, 20, 46, 80, 57], ⟨16, true, (79743/500000)⟩⟩, ⟨.polynomial 61, [71, 29, 46, 81, 91, 80, 58], ⟨67, true, (57539/500000)⟩⟩, ⟨.polynomial 62, [48, 36, 16, 95, 93, 40, 66], ⟨157, true, (4257/40000)⟩⟩, ⟨.polynomial 20, [14, 74, 84, 20, 25, 75, 61], ⟨467, true, (107433/1000000)⟩⟩, ⟨.polynomial 22, [96, 73, 10, 2, 12, 74, 68], ⟨567, true, (54517/500000)⟩⟩, ⟨.polynomial 23, [17, 78, 92, 86, 46, 1, 45], ⟨267, true, (99893/1000000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (99893/1000000)⟩, ⟨567, true, (54517/500000)⟩, ⟨467, true, (107433/1000000)⟩, ⟨157, true, (4257/40000)⟩, ⟨67, true, (57539/500000)⟩, ⟨16, true, (79743/500000)⟩, ⟨136, true, (76559/500000)⟩, ⟨789, true, (80513/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 63, [101, 76, 49, 96, 99, 39, 37], ⟨37, true, (206583/1000000)⟩⟩, ⟨.polynomial 27, [6, 97, 79], ⟨18, true, (172743/500000)⟩⟩, ⟨.polynomial 64, [6, 98, 78], ⟨78, true, (150539/500000)⟩⟩, ⟨.polynomial 70, [99, 73, 12], ⟨69, false, (127771/200000)⟩⟩, ⟨.polynomial 71, [96, 4, 6], ⟨247, true, (150163/500000)⟩⟩, ⟨.polynomial 30, [87, 7, 84], ⟨146, true, (293433/1000000)⟩⟩, ⟨.polynomial 65, [31, 71], ⟨357, true, (5351/31250)⟩⟩, ⟨.polynomial 66, [28, 37], ⟨149, true, (137581/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (137581/1000000)⟩, ⟨357, true, (5351/31250)⟩, ⟨146, true, (293433/1000000)⟩, ⟨247, true, (150163/500000)⟩, ⟨69, false, (127771/200000)⟩, ⟨78, true, (150539/500000)⟩, ⟨18, true, (172743/500000)⟩, ⟨37, true, (206583/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨149, true, (137581/1000000)⟩, ⟨357, true, (5351/31250)⟩, ⟨146, true, (293433/1000000)⟩, ⟨247, true, (150163/500000)⟩, ⟨69, false, (127771/200000)⟩, ⟨78, true, (150539/500000)⟩, ⟨18, true, (172743/500000)⟩, ⟨37, true, (206583/1000000)⟩, ⟨267, true, (99893/1000000)⟩, ⟨567, true, (54517/500000)⟩, ⟨467, true, (107433/1000000)⟩, ⟨157, true, (4257/40000)⟩, ⟨67, true, (57539/500000)⟩, ⟨136, true, (76559/500000)⟩, ⟨789, true, (80513/500000)⟩, ⟨137, true, (70937/500000)⟩, ⟨568, true, (157079/1000000)⟩, ⟨127, true, (14609/100000)⟩, ⟨589, true, (159723/1000000)⟩, ⟨259, true, (101597/500000)⟩, ⟨59, true, (135977/1000000)⟩, ⟨489, true, (17921/125000)⟩, ⟨145, true, (24891/200000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨169, true, (313959/1000000)⟩, ⟨148, true, (83567/250000)⟩, ⟨378, true, (7849/25000)⟩, ⟨146, false, (574707/1000000)⟩, ⟨78, false, (549453/1000000)⟩, ⟨45, true, (320547/1000000)⟩, ⟨126, true, (52197/250000)⟩, ⟨456, true, (69019/500000)⟩, ⟨578, true, (117021/500000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 33, 38, 40, 41, 46, 51, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [23], ⟨123, true, (114557/1000000)⟩⟩, ⟨.polynomial 38, [23], ⟨134, false, (175109/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [35, 11, 14, 75, 73, 56, 26], ⟨179, true, (63989/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 35, 8, 76, 23, 72], ⟨79, true, (24069/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [49, 36, 9, 77, 52, 44, 66], ⟨347, false, (60891/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 37, 10, 78, 51, 44], ⟨378, false, (216481/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [51, 38, 11, 79, 51], ⟨578, false, (482417/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 56, 3, 19, 36, 38, 64], ⟨457, true, (8413/62500)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (8413/62500)⟩, ⟨578, false, (482417/1000000)⟩, ⟨378, false, (216481/500000)⟩, ⟨347, false, (60891/100000)⟩, ⟨79, true, (24069/200000)⟩, ⟨179, true, (63989/500000)⟩, ⟨134, false, (175109/200000)⟩, ⟨123, true, (114557/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 57, 4, 20, 80, 24, 26], ⟨578, true, (58929/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [37, 59, 79, 21, 38, 1, 67], ⟨456, true, (34639/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [38, 60, 80, 22, 79, 24], ⟨689, true, (144721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 25, 7, 16, 40, 69, 68], ⟨457, true, (33701/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 14, 42, 78, 35, 75], ⟨346, true, (111987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 15, 43, 79, 54, 49], ⟨169, false, (488183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 70, 31, 17, 33, 71, 68], ⟨579, true, (26173/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 25, 23, 81, 83, 77, 41], ⟨368, true, (63989/500000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (63989/500000)⟩, ⟨579, true, (26173/250000)⟩, ⟨169, false, (488183/1000000)⟩, ⟨346, true, (111987/1000000)⟩, ⟨457, true, (33701/250000)⟩, ⟨689, true, (144721/1000000)⟩, ⟨456, true, (34639/250000)⟩, ⟨578, true, (58929/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 26, 77, 3, 15, 83, 33], ⟨126, true, (41771/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 67, 1, 78, 56, 10], ⟨568, false, (187533/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [45, 71, 28, 74, 85, 1], ⟨127, true, (146101/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 68, 16, 72, 44, 74, 40], ⟨478, true, (148557/1000000)⟩⟩, ⟨.polynomial 39, [27, 16, 79], ⟨39, true, (52491/125000)⟩⟩, ⟨.polynomial 40, [95, 94, 9], ⟨45, true, (80201/250000)⟩⟩, ⟨.polynomial 0, [67, 95, 13], ⟨78, false, (547779/1000000)⟩⟩, ⟨.polynomial 67, [89, 88, 13], ⟨245, true, (81139/250000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (81139/250000)⟩, ⟨78, false, (547779/1000000)⟩, ⟨45, true, (80201/250000)⟩, ⟨39, true, (52491/125000)⟩, ⟨478, true, (148557/1000000)⟩, ⟨127, true, (146101/1000000)⟩, ⟨568, false, (187533/500000)⟩, ⟨126, true, (41771/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [67, 90, 7], ⟨146, false, (7183/12500)⟩⟩, ⟨.polynomial 73, [89, 6, 36], ⟨125, true, (172763/500000)⟩⟩, ⟨.polynomial 44, [13, 87, 36], ⟨347, true, (15621/50000)⟩⟩, ⟨.polynomial 46, [40, 11, 79], ⟨138, true, (23381/62500)⟩⟩, ⟨.polynomial 47, [43, 87, 25], ⟨139, true, (90713/250000)⟩⟩, ⟨.polynomial 48, [90, 13, 79], ⟨378, true, (156989/500000)⟩⟩, ⟨.polynomial 49, [14, 90, 19], ⟨389, true, (365699/1000000)⟩⟩, ⟨.polynomial 50, [87, 11, 82], ⟨148, true, (334557/1000000)⟩⟩]
def state41 : List Endpoint := [⟨148, true, (334557/1000000)⟩, ⟨389, true, (365699/1000000)⟩, ⟨378, true, (156989/500000)⟩, ⟨139, true, (90713/250000)⟩, ⟨138, true, (23381/62500)⟩, ⟨347, true, (15621/50000)⟩, ⟨125, true, (172763/500000)⟩, ⟨146, false, (7183/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨148, true, (334557/1000000)⟩, ⟨389, true, (365699/1000000)⟩, ⟨378, true, (156989/500000)⟩, ⟨139, true, (90713/250000)⟩, ⟨138, true, (23381/62500)⟩, ⟨347, true, (15621/50000)⟩, ⟨125, true, (172763/500000)⟩, ⟨146, false, (7183/12500)⟩, ⟨245, true, (81139/250000)⟩, ⟨78, false, (547779/1000000)⟩, ⟨45, true, (80201/250000)⟩, ⟨39, true, (52491/125000)⟩, ⟨568, false, (187533/500000)⟩, ⟨126, true, (41771/200000)⟩, ⟨368, true, (63989/500000)⟩, ⟨579, true, (26173/250000)⟩, ⟨346, true, (111987/1000000)⟩, ⟨457, true, (33701/250000)⟩, ⟨578, true, (58929/250000)⟩, ⟨179, true, (63989/500000)⟩, ⟨134, false, (175109/200000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨149, true, (137581/1000000)⟩, ⟨357, true, (5351/31250)⟩, ⟨78, true, (150539/500000)⟩, ⟨18, true, (172743/500000)⟩, ⟨157, true, (4257/40000)⟩, ⟨789, true, (80513/500000)⟩, ⟨59, true, (135977/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 23, 29, 30, 31, 32, 33, 37, 38, 43, 46, 52, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [26, 18, 48], ⟨158, true, (435141/1000000)⟩⟩, ⟨.polynomial 52, [51, 20, 47], ⟨169, true, (156989/500000)⟩⟩, ⟨.polynomial 53, [50, 21, 29], ⟨189, true, (95501/250000)⟩⟩, ⟨.polynomial 54, [72, 71, 31, 28, 44], ⟨15, true, (63617/500000)⟩⟩, ⟨.polynomial 72, [12, 26, 68, 58, 43], ⟨145, true, (124581/1000000)⟩⟩, ⟨.polynomial 55, [60, 27, 59, 5, 37], ⟨489, true, (35873/250000)⟩⟩, ⟨.polynomial 56, [16, 57, 2, 60, 38], ⟨59, true, (17021/125000)⟩⟩, ⟨.polynomial 68, [15, 58, 13, 61, 39], ⟨259, true, (50913/250000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (50913/250000)⟩, ⟨59, true, (17021/125000)⟩, ⟨489, true, (35873/250000)⟩, ⟨145, true, (124581/1000000)⟩, ⟨15, true, (63617/500000)⟩, ⟨189, true, (95501/250000)⟩, ⟨169, true, (156989/500000)⟩, ⟨158, true, (435141/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [63, 59, 62, 7, 40], ⟨589, true, (160513/1000000)⟩⟩, ⟨.polynomial 58, [73, 59, 22, 62, 16], ⟨127, true, (73059/500000)⟩⟩, ⟨.polynomial 59, [79, 57, 77, 28, 19], ⟨568, true, (157843/1000000)⟩⟩, ⟨.polynomial 69, [78, 38, 77, 58, 20], ⟨689, true, (145163/1000000)⟩⟩, ⟨.polynomial 60, [60, 84, 14, 8, 16, 82, 54], ⟨137, true, (14203/100000)⟩⟩, ⟨.polynomial 14, [15, 6, 14, 83, 69, 82, 57], ⟨789, true, (161217/1000000)⟩⟩, ⟨.polynomial 15, [12, 43, 71, 78, 17, 77, 53], ⟨136, true, (153173/1000000)⟩⟩, ⟨.polynomial 18, [64, 26, 82, 18, 40, 72, 49], ⟨16, true, (79927/500000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (79927/500000)⟩, ⟨136, true, (153173/1000000)⟩, ⟨789, true, (161217/1000000)⟩, ⟨137, true, (14203/100000)⟩, ⟨689, true, (145163/1000000)⟩, ⟨568, true, (157843/1000000)⟩, ⟨127, true, (73059/500000)⟩, ⟨589, true, (160513/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 61, [63, 27, 40, 73, 83, 72, 50], ⟨67, true, (115329/1000000)⟩⟩, ⟨.polynomial 62, [42, 32, 14, 87, 85, 35, 58], ⟨157, true, (106809/1000000)⟩⟩, ⟨.polynomial 20, [34, 66, 76, 18, 23, 67, 53], ⟨467, true, (107531/1000000)⟩⟩, ⟨.polynomial 22, [88, 65, 10, 2, 12, 66, 60], ⟨567, true, (27301/250000)⟩⟩, ⟨.polynomial 23, [49, 70, 84, 78, 41, 1, 40], ⟨267, true, (49977/500000)⟩⟩, ⟨.polynomial 63, [93, 68, 44, 88, 91, 35, 33], ⟨37, true, (12927/62500)⟩⟩, ⟨.polynomial 27, [6, 89, 71], ⟨18, true, (172927/500000)⟩⟩, ⟨.polynomial 64, [6, 90, 70], ⟨78, true, (301329/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (301329/1000000)⟩, ⟨18, true, (172927/500000)⟩, ⟨37, true, (12927/62500)⟩, ⟨267, true, (49977/500000)⟩, ⟨567, true, (27301/250000)⟩, ⟨467, true, (107531/1000000)⟩, ⟨157, true, (106809/1000000)⟩, ⟨67, true, (115329/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 70, [91, 65, 12], ⟨69, false, (159583/250000)⟩⟩, ⟨.polynomial 71, [88, 4, 6], ⟨247, true, (60097/200000)⟩⟩, ⟨.polynomial 30, [79, 7, 76], ⟨146, true, (293531/1000000)⟩⟩, ⟨.polynomial 65, [29, 63], ⟨357, true, (85621/500000)⟩⟩, ⟨.polynomial 66, [26, 35], ⟨149, true, (13761/100000)⟩⟩, ⟨.polynomial 38, [24], ⟨134, false, (875419/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [60, 10, 13, 100, 98, 81, 28], ⟨179, true, (127981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [73, 49, 7, 101, 24, 97], ⟨79, true, (120449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (120449/1000000)⟩, ⟨179, true, (127981/1000000)⟩, ⟨134, false, (875419/1000000)⟩, ⟨149, true, (13761/100000)⟩, ⟨357, true, (85621/500000)⟩, ⟨146, true, (293531/1000000)⟩, ⟨247, true, (60097/200000)⟩, ⟨69, false, (159583/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [74, 50, 8, 102, 77, 69, 91], ⟨347, false, (121761/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 51, 9, 103, 76, 69], ⟨378, false, (432953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [76, 52, 10, 104, 76], ⟨578, false, (241083/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 81, 3, 18, 104, 24, 26], ⟨578, true, (236439/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [45, 83, 103, 19, 46, 53, 91], ⟨456, true, (138773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [46, 84, 104, 20, 103, 23], ⟨689, true, (29039/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [79, 24, 6, 14, 48, 93, 92], ⟨457, true, (1349/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [79, 12, 52, 102, 68, 99], ⟨346, true, (14/125)⟩⟩]
def state46 : List Endpoint := [⟨346, true, (14/125)⟩, ⟨457, true, (1349/10000)⟩, ⟨689, true, (29039/200000)⟩, ⟨456, true, (138773/1000000)⟩, ⟨578, true, (236439/1000000)⟩, ⟨578, false, (241083/500000)⟩, ⟨378, false, (432953/1000000)⟩, ⟨347, false, (121761/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨346, true, (14/125)⟩, ⟨457, true, (1349/10000)⟩, ⟨689, true, (29039/200000)⟩, ⟨456, true, (138773/1000000)⟩, ⟨578, true, (236439/1000000)⟩, ⟨578, false, (241083/500000)⟩, ⟨378, false, (432953/1000000)⟩, ⟨347, false, (121761/200000)⟩, ⟨79, true, (120449/1000000)⟩, ⟨179, true, (127981/1000000)⟩, ⟨134, false, (875419/1000000)⟩, ⟨149, true, (13761/100000)⟩, ⟨357, true, (85621/500000)⟩, ⟨146, true, (293531/1000000)⟩, ⟨247, true, (60097/200000)⟩, ⟨78, true, (301329/1000000)⟩, ⟨18, true, (172927/500000)⟩, ⟨37, true, (12927/62500)⟩, ⟨267, true, (49977/500000)⟩, ⟨467, true, (107531/1000000)⟩, ⟨157, true, (106809/1000000)⟩, ⟨136, true, (153173/1000000)⟩, ⟨789, true, (161217/1000000)⟩, ⟨137, true, (14203/100000)⟩, ⟨127, true, (73059/500000)⟩, ⟨259, true, (50913/250000)⟩, ⟨59, true, (17021/125000)⟩, ⟨489, true, (35873/250000)⟩, ⟨148, true, (334557/1000000)⟩, ⟨378, true, (156989/500000)⟩, ⟨146, false, (7183/12500)⟩, ⟨126, true, (41771/200000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 26, 27, 30, 32, 33, 34, 40, 42, 47, 53, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [44, 13, 31, 67, 42, 37], ⟨169, false, (19527/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 58, 25, 15, 26, 59, 56], ⟨579, true, (5237/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 21, 20, 69, 71, 65, 31], ⟨368, true, (127981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 22, 65, 3, 35, 71, 27], ⟨126, true, (208877/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 55, 1, 66, 44, 9], ⟨568, false, (374921/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [35, 59, 24, 62, 73, 1], ⟨127, true, (73061/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 56, 15, 60, 34, 62, 33], ⟨478, true, (37159/250000)⟩⟩, ⟨.polynomial 39, [24, 15, 67], ⟨39, true, (420281/1000000)⟩⟩]
def state47 : List Endpoint := [⟨39, true, (420281/1000000)⟩, ⟨478, true, (37159/250000)⟩, ⟨127, true, (73061/500000)⟩, ⟨568, false, (374921/1000000)⟩, ⟨126, true, (208877/1000000)⟩, ⟨368, true, (127981/1000000)⟩, ⟨579, true, (5237/50000)⟩, ⟨169, false, (19527/40000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [83, 82, 9], ⟨45, true, (3209/10000)⟩⟩, ⟨.polynomial 0, [55, 83, 13], ⟨78, false, (34191/62500)⟩⟩, ⟨.polynomial 67, [77, 76, 13], ⟨245, true, (324773/1000000)⟩⟩, ⟨.polynomial 43, [55, 78, 7], ⟨146, false, (287309/500000)⟩⟩, ⟨.polynomial 73, [77, 6, 32], ⟨125, true, (345931/1000000)⟩⟩, ⟨.polynomial 44, [13, 75, 32], ⟨347, true, (312531/1000000)⟩⟩, ⟨.polynomial 46, [35, 11, 67], ⟨138, true, (187077/500000)⟩⟩, ⟨.polynomial 47, [38, 75, 24], ⟨139, true, (363011/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (363011/1000000)⟩, ⟨138, true, (187077/500000)⟩, ⟨347, true, (312531/1000000)⟩, ⟨125, true, (345931/1000000)⟩, ⟨146, false, (287309/500000)⟩, ⟨245, true, (324773/1000000)⟩, ⟨78, false, (34191/62500)⟩, ⟨45, true, (3209/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [78, 13, 67], ⟨378, true, (313981/1000000)⟩⟩, ⟨.polynomial 49, [14, 78, 19], ⟨389, true, (11443/31250)⟩⟩, ⟨.polynomial 50, [75, 11, 70], ⟨148, true, (83659/250000)⟩⟩, ⟨.polynomial 51, [39, 23, 71], ⟨158, true, (54531/125000)⟩⟩, ⟨.polynomial 52, [74, 29, 70], ⟨169, true, (313981/1000000)⟩⟩, ⟨.polynomial 53, [73, 30, 43], ⟨189, true, (191099/500000)⟩⟩, ⟨.polynomial 54, [95, 94, 48, 38, 67], ⟨15, true, (63683/500000)⟩⟩, ⟨.polynomial 55, [82, 34, 81, 4, 59], ⟨489, true, (5741/40000)⟩⟩]
def state49 : List Endpoint := [⟨489, true, (5741/40000)⟩, ⟨15, true, (63683/500000)⟩, ⟨189, true, (191099/500000)⟩, ⟨169, true, (313981/1000000)⟩, ⟨158, true, (54531/125000)⟩, ⟨148, true, (83659/250000)⟩, ⟨389, true, (11443/31250)⟩, ⟨378, true, (313981/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [15, 79, 1, 82, 60], ⟨59, true, (136237/1000000)⟩⟩, ⟨.polynomial 68, [14, 80, 12, 83, 61], ⟨259, true, (203841/1000000)⟩⟩, ⟨.polynomial 57, [85, 81, 84, 6, 62], ⟨589, true, (160849/1000000)⟩⟩, ⟨.polynomial 58, [95, 81, 23, 84, 15], ⟨127, true, (146127/1000000)⟩⟩, ⟨.polynomial 59, [101, 79, 99, 32, 18], ⟨568, true, (6327/40000)⟩⟩, ⟨.polynomial 69, [100, 51, 99, 80, 19], ⟨689, true, (145387/1000000)⟩⟩, ⟨.polynomial 60, [82, 106, 13, 7, 15, 104, 76], ⟨137, true, (35521/250000)⟩⟩, ⟨.polynomial 14, [14, 6, 13, 105, 91, 104, 79], ⟨789, true, (40323/250000)⟩⟩]
def state50 : List Endpoint := [⟨789, true, (40323/250000)⟩, ⟨137, true, (35521/250000)⟩, ⟨689, true, (145387/1000000)⟩, ⟨568, true, (6327/40000)⟩, ⟨127, true, (146127/1000000)⟩, ⟨589, true, (160849/1000000)⟩, ⟨259, true, (203841/1000000)⟩, ⟨59, true, (136237/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨789, true, (40323/250000)⟩, ⟨137, true, (35521/250000)⟩, ⟨689, true, (145387/1000000)⟩, ⟨568, true, (6327/40000)⟩, ⟨127, true, (146127/1000000)⟩, ⟨589, true, (160849/1000000)⟩, ⟨259, true, (203841/1000000)⟩, ⟨59, true, (136237/1000000)⟩, ⟨489, true, (5741/40000)⟩, ⟨189, true, (191099/500000)⟩, ⟨169, true, (313981/1000000)⟩, ⟨148, true, (83659/250000)⟩, ⟨378, true, (313981/1000000)⟩, ⟨139, true, (363011/1000000)⟩, ⟨347, true, (312531/1000000)⟩, ⟨146, false, (287309/500000)⟩, ⟨78, false, (34191/62500)⟩, ⟨45, true, (3209/10000)⟩, ⟨39, true, (420281/1000000)⟩, ⟨568, false, (374921/1000000)⟩, ⟨126, true, (208877/1000000)⟩, ⟨368, true, (127981/1000000)⟩, ⟨579, true, (5237/50000)⟩, ⟨346, true, (14/125)⟩, ⟨578, true, (236439/1000000)⟩, ⟨134, false, (875419/1000000)⟩, ⟨357, true, (85621/500000)⟩, ⟨78, true, (301329/1000000)⟩, ⟨18, true, (172927/500000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨56, false, (14687/25000)⟩, ⟨247, false, (14687/25000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 18, 20, 22, 23, 24, 27, 28, 29, 30, 32, 36, 42, 44, 47, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [10, 30, 58, 63, 13, 62, 40], ⟨136, true, (15319/100000)⟩⟩, ⟨.polynomial 18, [51, 19, 67, 14, 29, 59, 36], ⟨16, true, (159979/1000000)⟩⟩, ⟨.polynomial 61, [50, 20, 29, 60, 68, 59, 37], ⟨67, true, (23083/200000)⟩⟩, ⟨.polynomial 62, [31, 25, 12, 72, 70, 27, 45], ⟨157, true, (106969/1000000)⟩⟩, ⟨.polynomial 20, [27, 53, 63, 15, 18, 54, 40], ⟨467, true, (107559/1000000)⟩⟩, ⟨.polynomial 22, [73, 52, 10, 2, 12, 53, 47], ⟨567, true, (13659/125000)⟩⟩, ⟨.polynomial 23, [36, 57, 69, 65, 35, 1, 31], ⟨267, true, (24993/250000)⟩⟩, ⟨.polynomial 63, [78, 55, 33, 73, 76, 28, 26], ⟨37, true, (51729/250000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (51729/250000)⟩, ⟨267, true, (24993/250000)⟩, ⟨567, true, (13659/125000)⟩, ⟨467, true, (107559/1000000)⟩, ⟨157, true, (106969/1000000)⟩, ⟨67, true, (23083/200000)⟩, ⟨16, true, (159979/1000000)⟩, ⟨136, true, (15319/100000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 27, [6, 74, 58], ⟨18, true, (345979/1000000)⟩⟩, ⟨.polynomial 64, [6, 75, 57], ⟨78, true, (60283/200000)⟩⟩, ⟨.polynomial 70, [76, 52, 12], ⟨69, false, (159527/250000)⟩⟩, ⟨.polynomial 71, [73, 4, 6], ⟨247, true, (300531/1000000)⟩⟩, ⟨.polynomial 30, [66, 7, 63], ⟨146, true, (293559/1000000)⟩⟩, ⟨.polynomial 65, [25, 50], ⟨357, true, (171243/1000000)⟩⟩, ⟨.polynomial 66, [24, 29], ⟨149, true, (68809/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [46, 9, 12, 84, 82, 67, 25], ⟨179, true, (63991/500000)⟩⟩]
def state52 : List Endpoint := [⟨179, true, (63991/500000)⟩, ⟨149, true, (68809/500000)⟩, ⟨357, true, (171243/1000000)⟩, ⟨146, true, (293559/1000000)⟩, ⟨247, true, (300531/1000000)⟩, ⟨69, false, (159527/250000)⟩, ⟨78, true, (60283/200000)⟩, ⟨18, true, (345979/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 40, 6, 85, 23, 81], ⟨79, true, (60243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [60, 41, 7, 86, 63, 55, 77], ⟨347, false, (608769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 42, 8, 87, 62, 55], ⟨378, false, (8659/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [62, 43, 9, 88, 62], ⟨578, false, (3013/6250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 67, 3, 17, 88, 23, 25], ⟨578, true, (236751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [37, 69, 87, 18, 86, 21], ⟨689, true, (727/5000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [64, 22, 5, 12, 39, 78, 77], ⟨457, true, (67469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 10, 43, 85, 53, 84], ⟨346, true, (28001/250000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (28001/250000)⟩, ⟨457, true, (67469/500000)⟩, ⟨689, true, (727/5000)⟩, ⟨578, true, (236751/1000000)⟩, ⟨578, false, (3013/6250)⟩, ⟨378, false, (8659/20000)⟩, ⟨347, false, (608769/1000000)⟩, ⟨79, true, (60243/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [65, 11, 44, 86, 63, 58], ⟨169, false, (122043/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 79, 29, 13, 31, 80, 77], ⟨579, true, (2619/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [58, 21, 19, 88, 90, 86, 38], ⟨368, true, (63991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 22, 86, 3, 56, 90, 31], ⟨126, true, (41777/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 76, 1, 87, 65, 8], ⟨568, false, (374871/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [4, 76, 13, 80, 40, 82, 37], ⟨478, true, (74329/500000)⟩⟩, ⟨.polynomial 39, [22, 13, 87], ⟨39, true, (210201/500000)⟩⟩, ⟨.polynomial 40, [101, 100, 8], ⟨45, true, (160469/500000)⟩⟩]
def state54 : List Endpoint := [⟨45, true, (160469/500000)⟩, ⟨39, true, (210201/500000)⟩, ⟨478, true, (74329/500000)⟩, ⟨568, false, (374871/1000000)⟩, ⟨126, true, (41777/200000)⟩, ⟨368, true, (63991/500000)⟩, ⟨579, true, (2619/25000)⟩, ⟨169, false, (122043/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨45, true, (160469/500000)⟩, ⟨39, true, (210201/500000)⟩, ⟨478, true, (74329/500000)⟩, ⟨568, false, (374871/1000000)⟩, ⟨126, true, (41777/200000)⟩, ⟨368, true, (63991/500000)⟩, ⟨579, true, (2619/25000)⟩, ⟨346, true, (28001/250000)⟩, ⟨689, true, (727/5000)⟩, ⟨578, true, (236751/1000000)⟩, ⟨179, true, (63991/500000)⟩, ⟨149, true, (68809/500000)⟩, ⟨357, true, (171243/1000000)⟩, ⟨78, true, (60283/200000)⟩, ⟨18, true, (345979/1000000)⟩, ⟨467, true, (107559/1000000)⟩, ⟨157, true, (106969/1000000)⟩, ⟨136, true, (15319/100000)⟩, ⟨789, true, (40323/250000)⟩, ⟨137, true, (35521/250000)⟩, ⟨59, true, (136237/1000000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (24819763887/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 16, 17, 18, 22, 23, 27, 28, 31, 32, 33, 39, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 0, [33, 58, 9], ⟨78, false, (68343/125000)⟩⟩, ⟨.polynomial 43, [32, 53, 5], ⟨146, false, (57461/100000)⟩⟩, ⟨.polynomial 44, [9, 51, 17], ⟨347, true, (312563/1000000)⟩⟩, ⟨.polynomial 46, [20, 8, 43], ⟨138, true, (93543/250000)⟩⟩, ⟨.polynomial 47, [23, 51, 14], ⟨139, true, (181533/500000)⟩⟩, ⟨.polynomial 48, [54, 10, 43], ⟨378, true, (156991/500000)⟩⟩, ⟨.polynomial 49, [11, 54, 14], ⟨389, true, (183191/500000)⟩⟩, ⟨.polynomial 50, [51, 9, 46], ⟨148, true, (167329/500000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (167329/500000)⟩, ⟨389, true, (183191/500000)⟩, ⟨378, true, (156991/500000)⟩, ⟨139, true, (181533/500000)⟩, ⟨138, true, (93543/250000)⟩, ⟨347, true, (312563/1000000)⟩, ⟨146, false, (57461/100000)⟩, ⟨78, false, (68343/125000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [24, 17, 47], ⟨158, true, (5459/12500)⟩⟩, ⟨.polynomial 52, [50, 19, 46], ⟨169, true, (156991/500000)⟩⟩, ⟨.polynomial 53, [49, 20, 28], ⟨189, true, (191137/500000)⟩⟩, ⟨.polynomial 54, [68, 67, 31, 25, 43], ⟨15, true, (127413/1000000)⟩⟩, ⟨.polynomial 55, [58, 23, 57, 4, 35], ⟨489, true, (71767/500000)⟩⟩, ⟨.polynomial 56, [13, 55, 1, 58, 36], ⟨59, true, (136263/1000000)⟩⟩, ⟨.polynomial 57, [60, 56, 59, 5, 37], ⟨589, true, (160993/1000000)⟩⟩, ⟨.polynomial 58, [68, 56, 19, 59, 13], ⟨127, true, (14613/100000)⟩⟩]
def state56 : List Endpoint := [⟨127, true, (14613/100000)⟩, ⟨589, true, (160993/1000000)⟩, ⟨59, true, (136263/1000000)⟩, ⟨489, true, (71767/500000)⟩, ⟨15, true, (127413/1000000)⟩, ⟨189, true, (191137/500000)⟩, ⟨169, true, (156991/500000)⟩, ⟨158, true, (5459/12500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 59, [73, 54, 71, 25, 15], ⟨568, true, (79159/500000)⟩⟩, ⟨.polynomial 69, [72, 35, 71, 55, 16], ⟨689, true, (145483/1000000)⟩⟩, ⟨.polynomial 60, [57, 78, 12, 6, 14, 76, 51], ⟨137, true, (142103/1000000)⟩⟩, ⟨.polynomial 14, [13, 5, 12, 77, 66, 76, 54], ⟨789, true, (40331/250000)⟩⟩, ⟨.polynomial 15, [10, 42, 68, 73, 15, 72, 50], ⟨136, true, (38299/250000)⟩⟩, ⟨.polynomial 18, [61, 22, 76, 16, 35, 69, 46], ⟨16, true, (160021/1000000)⟩⟩, ⟨.polynomial 61, [60, 23, 35, 70, 77, 69, 47], ⟨67, true, (28861/250000)⟩⟩, ⟨.polynomial 62, [37, 29, 12, 81, 79, 32, 55], ⟨157, true, (107033/1000000)⟩⟩]
def state57 : List Endpoint := [⟨157, true, (107033/1000000)⟩, ⟨67, true, (28861/250000)⟩, ⟨16, true, (160021/1000000)⟩, ⟨136, true, (38299/250000)⟩, ⟨789, true, (40331/250000)⟩, ⟨137, true, (142103/1000000)⟩, ⟨689, true, (145483/1000000)⟩, ⟨568, true, (79159/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 20, [31, 63, 73, 16, 21, 64, 50], ⟨467, true, (6723/62500)⟩⟩, ⟨.polynomial 63, [85, 63, 37, 80, 83, 30, 28], ⟨37, true, (6467/31250)⟩⟩, ⟨.polynomial 27, [4, 81, 66], ⟨18, true, (346021/1000000)⟩⟩, ⟨.polynomial 64, [4, 82, 65], ⟨78, true, (75361/250000)⟩⟩, ⟨.polynomial 70, [83, 60, 10], ⟨69, false, (159503/250000)⟩⟩, ⟨.polynomial 74, [8, 34, 69], ⟨138, true, (187089/500000)⟩⟩, ⟨.polynomial 75, [11, 77, 40], ⟨139, true, (72617/200000)⟩⟩, ⟨.polynomial 30, [75, 6, 72], ⟨146, true, (4587/15625)⟩⟩]
def state58 : List Endpoint := [⟨146, true, (4587/15625)⟩, ⟨139, true, (72617/200000)⟩, ⟨138, true, (187089/500000)⟩, ⟨69, false, (159503/250000)⟩, ⟨78, true, (75361/250000)⟩, ⟨18, true, (346021/1000000)⟩, ⟨37, true, (6467/31250)⟩, ⟨467, true, (6723/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 65, [26, 59], ⟨357, true, (42811/250000)⟩⟩, ⟨.polynomial 66, [23, 31], ⟨149, true, (137621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 43, 6, 92, 20, 88], ⟨79, true, (241/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [68, 44, 7, 93, 71, 63, 85], ⟨347, false, (152189/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 45, 8, 94, 70, 63], ⟨378, false, (432949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [70, 46, 9, 95, 70], ⟨578, false, (482051/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 75, 3, 15, 95, 21, 23], ⟨578, true, (47377/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [38, 77, 94, 16, 93, 19], ⟨689, true, (9093/62500)⟩⟩]
def state59 : List Endpoint := [⟨689, true, (9093/62500)⟩, ⟨578, true, (47377/200000)⟩, ⟨578, false, (482051/1000000)⟩, ⟨378, false, (432949/1000000)⟩, ⟨347, false, (152189/250000)⟩, ⟨79, true, (241/2000)⟩, ⟨149, true, (137621/1000000)⟩, ⟨357, true, (42811/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨689, true, (9093/62500)⟩, ⟨578, true, (47377/200000)⟩, ⟨578, false, (482051/1000000)⟩, ⟨378, false, (432949/1000000)⟩, ⟨347, false, (152189/250000)⟩, ⟨79, true, (241/2000)⟩, ⟨149, true, (137621/1000000)⟩, ⟨357, true, (42811/250000)⟩, ⟨146, true, (4587/15625)⟩, ⟨139, true, (72617/200000)⟩, ⟨138, true, (187089/500000)⟩, ⟨78, true, (75361/250000)⟩, ⟨18, true, (346021/1000000)⟩, ⟨37, true, (6467/31250)⟩, ⟨467, true, (6723/62500)⟩, ⟨157, true, (107033/1000000)⟩, ⟨789, true, (40331/250000)⟩, ⟨127, true, (14613/100000)⟩, ⟨59, true, (136263/1000000)⟩, ⟨489, true, (71767/500000)⟩, ⟨148, true, (167329/500000)⟩, ⟨378, true, (156991/500000)⟩, ⟨146, false, (57461/100000)⟩, ⟨45, true, (160469/500000)⟩, ⟨126, true, (41777/200000)⟩, ⟨368, true, (63991/500000)⟩, ⟨179, true, (63991/500000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23253/50000)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨358, false, (23253/50000)⟩, ⟨345, false, (23253/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 20, 24, 26, 27, 32, 34, 38, 40, 44, 45, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [37, 16, 5, 11, 23, 50, 49], ⟨457, true, (134953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [37, 9, 25, 57, 29, 56], ⟨346, true, (22401/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [38, 10, 26, 58, 37, 32], ⟨169, false, (488171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [7, 17, 56, 1, 30, 60, 20], ⟨126, true, (208887/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [7, 46, 29, 57, 37, 6], ⟨568, false, (187427/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [27, 50, 19, 53, 62, 1], ⟨127, true, (146131/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [3, 47, 32, 51, 26, 53, 25], ⟨478, true, (18583/125000)⟩⟩, ⟨.polynomial 39, [20, 12, 58], ⟨39, true, (105111/250000)⟩⟩]
def state60 : List Endpoint := [⟨39, true, (105111/250000)⟩, ⟨478, true, (18583/125000)⟩, ⟨127, true, (146131/1000000)⟩, ⟨568, false, (187427/500000)⟩, ⟨126, true, (208887/1000000)⟩, ⟨169, false, (488171/1000000)⟩, ⟨346, true, (22401/200000)⟩, ⟨457, true, (134953/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 40, [71, 70, 7], ⟨45, true, (320953/1000000)⟩⟩, ⟨.polynomial 0, [47, 71, 10], ⟨78, false, (54661/100000)⟩⟩, ⟨.polynomial 44, [8, 63, 24], ⟨347, true, (312573/1000000)⟩⟩, ⟨.polynomial 49, [36, 63, 11], ⟨389, true, (36647/100000)⟩⟩, ⟨.polynomial 50, [60, 5, 55], ⟨148, true, (41833/125000)⟩⟩, ⟨.polynomial 51, [28, 14, 56], ⟨158, true, (218459/500000)⟩⟩, ⟨.polynomial 54, [75, 74, 32, 26, 51], ⟨15, true, (12743/100000)⟩⟩, ⟨.polynomial 55, [65, 21, 64, 2, 44], ⟨489, true, (143537/1000000)⟩⟩]
def state61 : List Endpoint := [⟨489, true, (143537/1000000)⟩, ⟨15, true, (12743/100000)⟩, ⟨158, true, (218459/500000)⟩, ⟨148, true, (41833/125000)⟩, ⟨389, true, (36647/100000)⟩, ⟨347, true, (312573/1000000)⟩, ⟨78, false, (54661/100000)⟩, ⟨45, true, (320953/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [7, 62, 1, 65, 45], ⟨59, true, (136273/1000000)⟩⟩, ⟨.polynomial 57, [67, 63, 66, 3, 46], ⟨589, true, (161053/1000000)⟩⟩, ⟨.polynomial 59, [79, 60, 77, 19, 8], ⟨568, true, (7919/50000)⟩⟩, ⟨.polynomial 69, [78, 35, 77, 61, 9], ⟨689, true, (36381/250000)⟩⟩, ⟨.polynomial 60, [63, 84, 41, 5, 30, 82, 58], ⟨137, true, (14211/100000)⟩⟩, ⟨.polynomial 14, [42, 4, 9, 83, 72, 82, 60], ⟨789, true, (161337/1000000)⟩⟩, ⟨.polynomial 18, [66, 14, 81, 31, 34, 74, 53], ⟨16, true, (40009/250000)⟩⟩, ⟨.polynomial 61, [65, 15, 34, 75, 82, 74, 54], ⟨67, true, (57727/500000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (57727/500000)⟩, ⟨16, true, (40009/250000)⟩, ⟨789, true, (161337/1000000)⟩, ⟨137, true, (14211/100000)⟩, ⟨689, true, (36381/250000)⟩, ⟨568, true, (7919/50000)⟩, ⟨589, true, (161053/1000000)⟩, ⟨59, true, (136273/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (57727/500000)⟩, ⟨16, true, (40009/250000)⟩, ⟨789, true, (161337/1000000)⟩, ⟨137, true, (14211/100000)⟩, ⟨689, true, (36381/250000)⟩, ⟨568, true, (7919/50000)⟩, ⟨589, true, (161053/1000000)⟩, ⟨59, true, (136273/1000000)⟩, ⟨489, true, (143537/1000000)⟩, ⟨148, true, (41833/125000)⟩, ⟨347, true, (312573/1000000)⟩, ⟨45, true, (320953/1000000)⟩, ⟨127, true, (146131/1000000)⟩, ⟨568, false, (187427/500000)⟩, ⟨169, false, (488171/1000000)⟩, ⟨346, true, (22401/200000)⟩, ⟨578, true, (47377/200000)⟩, ⟨357, true, (42811/250000)⟩, ⟨368, true, (63991/500000)⟩, ⟨179, true, (63991/500000)⟩, ⟨123, true, (114557/1000000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨345, false, (23253/50000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨34, false, (52542907859/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 18, 19, 21, 22, 25, 31, 49, 50, 51, 52, 53, 55, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 20, [15, 32, 42, 9, 10, 33, 24], ⟨467, true, (10757/100000)⟩⟩, ⟨.polynomial 63, [54, 32, 18, 49, 52, 19, 14], ⟨37, true, (206953/1000000)⟩⟩, ⟨.polynomial 27, [3, 50, 35], ⟨18, true, (86509/250000)⟩⟩, ⟨.polynomial 64, [3, 51, 34], ⟨78, true, (150727/500000)⟩⟩, ⟨.polynomial 70, [52, 31, 8], ⟨69, false, (637971/1000000)⟩⟩, ⟨.polynomial 28, [20, 47, 4], ⟨347, true, (12503/40000)⟩⟩, ⟨.polynomial 75, [9, 46, 25], ⟨139, true, (90773/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [35, 23, 3, 58, 14, 54], ⟨79, true, (24101/200000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (24101/200000)⟩, ⟨139, true, (90773/250000)⟩, ⟨347, true, (12503/40000)⟩, ⟨69, false, (637971/1000000)⟩, ⟨78, true, (150727/500000)⟩, ⟨18, true, (86509/250000)⟩, ⟨37, true, (206953/1000000)⟩, ⟨467, true, (10757/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [36, 24, 4, 59, 37, 33, 51], ⟨347, false, (38047/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [4, 39, 1, 9, 59, 14, 15], ⟨578, true, (236943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [37, 12, 2, 6, 21, 49, 48], ⟨457, true, (134959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 10, 53, 26, 31, 57, 23], ⟨126, true, (26111/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [26, 42, 31, 46, 21, 48, 20], ⟨478, true, (74333/500000)⟩⟩, ⟨.polynomial 39, [11, 5, 53], ⟨39, true, (210229/500000)⟩⟩, ⟨.polynomial 40, [66, 65, 3], ⟨45, true, (320959/1000000)⟩⟩, ⟨.polynomial 50, [52, 2, 47], ⟨148, true, (167333/500000)⟩⟩]
def state64 : List Endpoint := [⟨148, true, (167333/500000)⟩, ⟨45, true, (320959/1000000)⟩, ⟨39, true, (210229/500000)⟩, ⟨478, true, (74333/500000)⟩, ⟨126, true, (26111/125000)⟩, ⟨457, true, (134959/1000000)⟩, ⟨578, true, (236943/1000000)⟩, ⟨347, false, (38047/62500)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨148, true, (167333/500000)⟩, ⟨45, true, (320959/1000000)⟩, ⟨39, true, (210229/500000)⟩, ⟨126, true, (26111/125000)⟩, ⟨578, true, (236943/1000000)⟩, ⟨139, true, (90773/250000)⟩, ⟨347, true, (12503/40000)⟩, ⟨78, true, (150727/500000)⟩, ⟨18, true, (86509/250000)⟩, ⟨59, true, (136273/1000000)⟩, ⟨346, true, (22401/200000)⟩, ⟨234, true, (114557/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411891945741/627500000000)⟩, ⟨138, false, (411891945741/627500000000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 4, 6, 9, 10, 12, 13, 23, 31, 37, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [33, 32, 9, 8, 16], ⟨15, true, (31859/250000)⟩⟩, ⟨.polynomial 56, [2, 23, 0, 25, 13], ⟨59, true, (34069/250000)⟩⟩, ⟨.polynomial 18, [22, 4, 33, 7, 10, 28, 15], ⟨16, true, (160041/1000000)⟩⟩, ⟨.polynomial 61, [21, 5, 10, 29, 34, 28, 16], ⟨67, true, (57729/500000)⟩⟩, ⟨.polynomial 20, [14, 23, 31, 4, 10, 24, 18], ⟨467, true, (107571/1000000)⟩⟩, ⟨.polynomial 27, [2, 36, 25], ⟨18, true, (346041/1000000)⟩⟩, ⟨.polynomial 64, [2, 37, 24], ⟨78, true, (150729/500000)⟩⟩, ⟨.polynomial 30, [30, 2, 28], ⟨146, true, (293571/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (293571/1000000)⟩, ⟨78, true, (150729/500000)⟩, ⟨18, true, (346041/1000000)⟩, ⟨467, true, (107571/1000000)⟩, ⟨67, true, (57729/500000)⟩, ⟨16, true, (160041/1000000)⟩, ⟨59, true, (34069/250000)⟩, ⟨15, true, (31859/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [25, 12, 1, 42, 6, 38], ⟨79, true, (60253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [24, 1, 12, 38, 20, 37], ⟨346, true, (56003/500000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (56003/500000)⟩, ⟨79, true, (60253/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-346041/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-56003/500000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-293571/1000000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-150729/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-60253/500000),[])]
def factor7 : Polynomial := [(1,[5]),(-1,[3])]
def factor8 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation9
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation9
def factor9 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation10
def factor10 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (346041/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((346041/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (56003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((56003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (293571/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((293571/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (150729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((150729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (60253/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((60253/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation9.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation9.rel.index facts true).getD [] = (CoordinateRelation9.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.rel.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(265227/500000)), ((31/251),(31657/55000)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((413491/1000000),(415909/500000)), ((43301/200000),(145731/250000)), ((12733/100000),(58057/100000)), ((424963/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464233/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(265227/500000)), ((31/251),(31657/55000)), ((26747/50000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((107069/200000),(220/251)), ((103047/250000),(166579/200000)), ((43301/200000),(145731/250000)), ((12733/100000),(116463/200000)), ((424963/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(92931/200000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(92931/200000)⟩, ⟨1,0,false,(265227/500000)⟩, ⟨2,3,true,(107069/200000)⟩, ⟨3,6,false,(166579/200000)⟩, ⟨4,7,false,(145731/250000)⟩, ⟨5,9,true,(424963/1000000)⟩, ⟨6,8,true,(12733/100000)⟩, ⟨7,5,true,(107069/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(265227/500000)), ((31/251),(31657/55000)), ((107069/200000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((535603/1000000),(220/251)), ((413173/1000000),(207983/250000)), ((43301/200000),(145731/250000)), ((12733/100000),(72611/125000)), ((424963/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464397/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,4,true,(107069/200000)⟩, ⟨9,6,true,(413173/1000000)⟩, ⟨10,8,false,(72611/125000)⟩, ⟨11,2,true,(107069/200000)⟩, ⟨0,11,false,(464397/1000000)⟩, ⟨2,3,true,(535603/1000000)⟩, ⟨3,6,false,(207983/250000)⟩, ⟨7,5,true,(535603/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(265227/500000)), ((31/251),(31657/55000)), ((535603/1000000),(220/251)), ((535767/1000000),(220/251)), ((535603/1000000),(220/251)), ((535767/1000000),(220/251)), ((413367/1000000),(415909/500000)), ((43301/200000),(145731/250000)), ((12733/100000),(290347/500000)), ((424963/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464233/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨8,4,true,(535603/1000000)⟩, ⟨9,6,true,(413367/1000000)⟩, ⟨10,8,false,(290347/500000)⟩, ⟨11,2,true,(535603/1000000)⟩, ⟨0,11,false,(464233/1000000)⟩, ⟨2,3,true,(535767/1000000)⟩, ⟨3,6,false,(415909/500000)⟩, ⟨7,5,true,(535767/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨8,4,true,(535767/1000000)⟩, ⟨9,6,true,(413491/1000000)⟩, ⟨10,8,false,(58057/100000)⟩, ⟨11,2,true,(535767/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state66, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  exact coordinate_bounds p hbox hs hstate66


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((7007476658293/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((312740016859/12550000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1130990382221/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((88630927/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((48194060993/2761000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-112654730881/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((44803/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-379664584829/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-811267032673/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164560161149461/251000000000000))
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (464233/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (464233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((464233/1000000))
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
    cap_seed hs (4,5,1) true (464233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464233/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((164560161149461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((164560161149461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (464233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((464233/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,5) true (464233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464233/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,4,5) true (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164560161149461/251000000000000))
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
    cap_seed hs (0,4,9) true (52012196973/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52012196973/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164560161149461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (494974973493/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((494974973493/1000000000000))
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
    cap_seed hs (0,3,4) true (26263731287/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26263731287/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (535767/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535767/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86439838850539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86439838850539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535767/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535767/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,7,9,5,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 75, 67], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [83, 68, 82, 76, 18], ⟨37, true, (180409/1000000)⟩⟩, ⟨.polynomial 2, [77, 68, 75, 69, 19], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [88, 66, 87, 68, 29], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [67, 64, 66, 65, 18], ⟨126, true, (29459/200000)⟩⟩, ⟨.polynomial 5, [1, 59, 69, 61, 11], ⟨234, true, (113491/1000000)⟩⟩, ⟨.polynomial 6, [0, 47, 68, 62, 19], ⟨346, true, (54881/500000)⟩⟩, ⟨.polynomial 7, [81, 49, 80, 50, 26], ⟨589, true, (27909/250000)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (27909/250000)⟩, ⟨346, true, (54881/500000)⟩, ⟨234, true, (113491/1000000)⟩, ⟨126, true, (29459/200000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180409/1000000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 44, 60, 50, 11], ⟨359, true, (16509/125000)⟩⟩, ⟨.polynomial 9, [72, 40, 67, 49, 11], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [66, 46, 60, 54, 18], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [67, 42, 62, 51, 13], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [88, 4, 78, 55, 29], ⟨489, true, (109171/1000000)⟩⟩, ⟨.polynomial 13, [83, 5, 79, 49, 13], ⟨59, true, (21717/200000)⟩⟩, ⟨.polynomial 14, [61, 0, 59, 89, 60, 88, 36], ⟨789, true, (137803/1000000)⟩⟩, ⟨.polynomial 15, [47, 9, 63, 78, 65, 77, 27], ⟨136, true, (27873/200000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (27873/200000)⟩, ⟨789, true, (137803/1000000)⟩, ⟨59, true, (21717/200000)⟩, ⟨489, true, (109171/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (16509/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 61, 83, 7, 90, 62, 36], ⟨578, true, (4741/31250)⟩⟩, ⟨.polynomial 17, [50, 97, 85, 67, 88, 65, 21], ⟨16, true, (118729/1000000)⟩⟩, ⟨.polynomial 18, [58, 63, 49, 71, 57, 64, 23], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [12, 50, 68, 58, 74, 52, 25], ⟨467, true, (47361/500000)⟩⟩, ⟨.polynomial 20, [13, 49, 68, 59, 73, 53, 26], ⟨469, true, (62931/500000)⟩⟩, ⟨.polynomial 21, [95, 48, 13, 90, 7, 49, 36], ⟨567, true, (97003/1000000)⟩⟩, ⟨.polynomial 22, [16, 56, 85, 71, 18, 2, 31], ⟨267, true, (97141/1000000)⟩⟩, ⟨.polynomial 23, [80, 53, 67, 69, 79, 58, 31], ⟨479, true, (19969/200000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (19969/200000)⟩, ⟨267, true, (97141/1000000)⟩, ⟨567, true, (97003/1000000)⟩, ⟨469, true, (62931/500000)⟩, ⟨467, true, (47361/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨16, true, (118729/1000000)⟩, ⟨578, true, (4741/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [46, 22, 99], ⟨357, false, (301543/500000)⟩⟩, ⟨.polynomial 25, [100, 42, 8], ⟨78, false, (631783/1000000)⟩⟩, ⟨.polynomial 26, [8, 94, 59], ⟨18, true, (304729/1000000)⟩⟩, ⟨.polynomial 27, [20, 76, 7], ⟨347, true, (74371/250000)⟩⟩, ⟨.polynomial 28, [21, 76, 7], ⟨349, true, (20539/62500)⟩⟩, ⟨.polynomial 29, [69, 9, 63], ⟨146, true, (140361/500000)⟩⟩, ⟨.polynomial 30, [70, 11, 61], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 31, [68, 14, 62], ⟨158, true, (21107/62500)⟩⟩]
def state3 : List Endpoint := [⟨158, true, (21107/62500)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (140361/500000)⟩, ⟨349, true, (20539/62500)⟩, ⟨347, true, (74371/250000)⟩, ⟨18, true, (304729/1000000)⟩, ⟨78, false, (631783/1000000)⟩, ⟨357, false, (301543/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 38], ⟨13, true, (54717/500000)⟩⟩, ⟨.polynomial 33, [80, 7], ⟨38, true, (21339/200000)⟩⟩, ⟨.polynomial 34, [81, 9], ⟨358, true, (57261/500000)⟩⟩, ⟨.polynomial 35, [7, 45], ⟨357, true, (162487/1000000)⟩⟩, ⟨.polynomial 36, [30], ⟨123, true, (113491/1000000)⟩⟩, ⟨.polynomial 37, [93], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [64, 100, 116, 121, 63, 57], ⟨56, false, (296183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 85, 36, 37, 118, 96, 81], ⟨457, true, (117361/1000000)⟩⟩]
def state4 : List Endpoint := [⟨457, true, (117361/1000000)⟩, ⟨56, false, (296183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (113491/1000000)⟩, ⟨357, true, (162487/1000000)⟩, ⟨358, true, (57261/500000)⟩, ⟨38, true, (21339/200000)⟩, ⟨13, true, (54717/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨457, true, (117361/1000000)⟩, ⟨56, false, (296183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (113491/1000000)⟩, ⟨357, true, (162487/1000000)⟩, ⟨358, true, (57261/500000)⟩, ⟨38, true, (21339/200000)⟩, ⟨13, true, (54717/500000)⟩, ⟨158, true, (21107/62500)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (140361/500000)⟩, ⟨349, true, (20539/62500)⟩, ⟨347, true, (74371/250000)⟩, ⟨18, true, (304729/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨267, true, (97141/1000000)⟩, ⟨567, true, (97003/1000000)⟩, ⟨467, true, (47361/500000)⟩, ⟨16, true, (118729/1000000)⟩, ⟨136, true, (27873/200000)⟩, ⟨789, true, (137803/1000000)⟩, ⟨59, true, (21717/200000)⟩, ⟨489, true, (109171/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨359, true, (16509/125000)⟩, ⟨589, true, (27909/250000)⟩, ⟨234, true, (113491/1000000)⟩, ⟨126, true, (29459/200000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180409/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 41, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 89, 92, 94, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 114, 115, 117, 119, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [49, 69, 30, 31, 89, 5, 27], ⟨578, true, (88259/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [49, 1, 91, 92, 56, 44], ⟨247, false, (293623/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 18, 88, 92, 89, 64, 61], ⟨179, true, (122201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [49, 2, 87, 93, 96, 9], ⟨37, true, (90931/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [50, 3, 88, 94, 50], ⟨78, false, (606977/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [51, 4, 89, 95, 26, 88], ⟨79, true, (541/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [52, 5, 90, 96, 58, 45, 80], ⟨347, false, (617799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [53, 6, 91, 97, 58, 12], ⟨357, false, (492343/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, false, (492343/1000000)⟩, ⟨347, false, (617799/1000000)⟩, ⟨79, true, (541/5000)⟩, ⟨78, false, (606977/1000000)⟩, ⟨37, true, (90931/500000)⟩, ⟨179, true, (122201/1000000)⟩, ⟨247, false, (293623/500000)⟩, ⟨578, true, (88259/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [54, 7, 92, 98, 58, 45], ⟨378, false, (432671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [54, 69, 94, 27, 96, 53], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 70, 95, 28, 102, 78, 77], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [56, 71, 96, 29, 100, 19], ⟨568, true, (1991/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 68, 6, 98, 104, 1, 78], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 69, 7, 99, 102, 1, 40], ⟨578, true, (39557/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 71, 99, 100, 106, 1, 81], ⟨456, true, (126269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 72, 100, 101, 98, 35], ⟨689, true, (127447/1000000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (127447/1000000)⟩, ⟨456, true, (126269/1000000)⟩, ⟨578, true, (39557/200000)⟩, ⟨457, true, (24827/200000)⟩, ⟨568, true, (1991/15625)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (432671/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [59, 1, 94, 96, 70, 64], ⟨56, false, (293623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [60, 2, 95, 97, 59, 85], ⟨146, false, (76289/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [60, 28, 47, 98, 71, 65, 105], ⟨69, false, (162011/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 29, 48, 99, 47, 94], ⟨346, true, (21997/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 30, 49, 100, 60, 53], ⟨169, false, (247899/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 38, 36, 101, 103, 95, 91], ⟨368, true, (15307/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 87, 45, 34, 48, 88, 84], ⟨579, true, (19429/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [16, 40, 95, 3, 26, 104, 48], ⟨126, true, (202067/1000000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (202067/1000000)⟩, ⟨579, true, (19429/200000)⟩, ⟨368, true, (15307/125000)⟩, ⟨169, false, (247899/500000)⟩, ⟨346, true, (21997/200000)⟩, ⟨69, false, (162011/250000)⟩, ⟨146, false, (76289/125000)⟩, ⟨56, false, (293623/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, true, (202067/1000000)⟩, ⟨579, true, (19429/200000)⟩, ⟨368, true, (15307/125000)⟩, ⟨169, false, (247899/500000)⟩, ⟨346, true, (21997/200000)⟩, ⟨69, false, (162011/250000)⟩, ⟨146, false, (76289/125000)⟩, ⟨56, false, (293623/500000)⟩, ⟨689, true, (127447/1000000)⟩, ⟨456, true, (126269/1000000)⟩, ⟨578, true, (39557/200000)⟩, ⟨457, true, (24827/200000)⟩, ⟨378, false, (432671/1000000)⟩, ⟨357, false, (492343/1000000)⟩, ⟨79, true, (541/5000)⟩, ⟨37, true, (90931/500000)⟩, ⟨179, true, (122201/1000000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (113491/1000000)⟩, ⟨357, true, (162487/1000000)⟩, ⟨13, true, (54717/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨146, true, (140361/500000)⟩, ⟨349, true, (20539/62500)⟩, ⟨18, true, (304729/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨467, true, (47361/500000)⟩, ⟨136, true, (27873/200000)⟩, ⟨789, true, (137803/1000000)⟩, ⟨59, true, (21717/200000)⟩, ⟨489, true, (109171/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨578, false, (100899/200000)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 18, 20, 21, 22, 26, 27, 28, 31, 33, 34, 35, 37, 38, 41, 43, 44, 45, 46, 48, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 73, 74, 75, 76, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 51, 2, 63, 21, 78, 25], ⟨16, true, (71021/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [13, 52, 3, 64, 16, 76], ⟨67, true, (99059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [14, 53, 4, 65, 26, 28, 33], ⟨469, true, (9439/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [15, 54, 5, 66, 41, 36], ⟨568, false, (387403/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 58, 31, 62, 70, 32], ⟨137, true, (126989/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [8, 55, 21, 59, 27, 62, 36], ⟨478, true, (67319/500000)⟩⟩, ⟨.polynomial 38, [21, 20, 67], ⟨39, true, (191531/500000)⟩⟩, ⟨.polynomial 39, [88, 87, 18], ⟨45, true, (62027/200000)⟩⟩]
def state8 : List Endpoint := [⟨45, true, (62027/200000)⟩, ⟨39, true, (191531/500000)⟩, ⟨478, true, (67319/500000)⟩, ⟨137, true, (126989/1000000)⟩, ⟨568, false, (387403/1000000)⟩, ⟨469, true, (9439/62500)⟩, ⟨67, true, (99059/1000000)⟩, ⟨16, true, (71021/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [53, 88, 18], ⟨78, false, (58571/100000)⟩⟩, ⟨.polynomial 40, [8, 85, 62], ⟨18, true, (164021/500000)⟩⟩, ⟨.polynomial 41, [8, 86, 61], ⟨78, true, (285059/1000000)⟩⟩, ⟨.polynomial 42, [54, 82, 11], ⟨146, false, (145357/250000)⟩⟩, ⟨.polynomial 43, [16, 75, 39], ⟨347, true, (297707/1000000)⟩⟩, ⟨.polynomial 44, [17, 75, 10], ⟨349, true, (354009/1000000)⟩⟩, ⟨.polynomial 45, [42, 16, 67], ⟨138, true, (354821/1000000)⟩⟩, ⟨.polynomial 46, [10, 76, 31], ⟨139, true, (34219/100000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (34219/100000)⟩, ⟨138, true, (354821/1000000)⟩, ⟨349, true, (354009/1000000)⟩, ⟨347, true, (297707/1000000)⟩, ⟨146, false, (145357/250000)⟩, ⟨78, true, (285059/1000000)⟩, ⟨18, true, (164021/500000)⟩, ⟨78, false, (58571/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [79, 18, 67], ⟨378, true, (38557/125000)⟩⟩, ⟨.polynomial 48, [19, 79, 25], ⟨389, true, (342903/1000000)⟩⟩, ⟨.polynomial 49, [76, 12, 70], ⟨148, true, (160319/500000)⟩⟩, ⟨.polynomial 50, [75, 29, 71], ⟨158, true, (76757/200000)⟩⟩, ⟨.polynomial 51, [74, 36, 70], ⟨169, true, (308201/1000000)⟩⟩, ⟨.polynomial 52, [73, 37, 50], ⟨189, true, (88251/250000)⟩⟩, ⟨.polynomial 53, [101, 99, 52, 12, 66], ⟨15, true, (28569/250000)⟩⟩, ⟨.polynomial 2, [103, 97, 53, 12, 68], ⟨79, true, (108951/1000000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (108951/1000000)⟩, ⟨15, true, (28569/250000)⟩, ⟨189, true, (88251/250000)⟩, ⟨169, true, (308201/1000000)⟩, ⟨158, true, (76757/200000)⟩, ⟨148, true, (160319/500000)⟩, ⟨389, true, (342903/1000000)⟩, ⟨378, true, (38557/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [43, 89, 97, 90, 61], ⟨234, true, (114543/1000000)⟩⟩, ⟨.polynomial 6, [0, 48, 96, 91, 68], ⟨346, true, (55161/500000)⟩⟩, ⟨.polynomial 54, [86, 58, 85, 7, 44], ⟨489, true, (2059/15625)⟩⟩, ⟨.polynomial 55, [19, 82, 4, 86, 45], ⟨59, true, (128987/1000000)⟩⟩, ⟨.polynomial 8, [95, 83, 92, 87, 46], ⟨359, true, (200367/1000000)⟩⟩, ⟨.polynomial 56, [89, 84, 88, 9, 47], ⟨589, true, (28981/200000)⟩⟩, ⟨.polynomial 57, [102, 84, 30, 88, 18], ⟨127, true, (71663/500000)⟩⟩, ⟨.polynomial 58, [110, 82, 107, 41, 22], ⟨568, true, (141599/1000000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (141599/1000000)⟩, ⟨127, true, (71663/500000)⟩, ⟨589, true, (28981/200000)⟩, ⟨359, true, (200367/1000000)⟩, ⟨59, true, (128987/1000000)⟩, ⟨489, true, (2059/15625)⟩, ⟨346, true, (55161/500000)⟩, ⟨234, true, (114543/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨568, true, (141599/1000000)⟩, ⟨127, true, (71663/500000)⟩, ⟨589, true, (28981/200000)⟩, ⟨359, true, (200367/1000000)⟩, ⟨59, true, (128987/1000000)⟩, ⟨489, true, (2059/15625)⟩, ⟨346, true, (55161/500000)⟩, ⟨234, true, (114543/1000000)⟩, ⟨79, true, (108951/1000000)⟩, ⟨15, true, (28569/250000)⟩, ⟨189, true, (88251/250000)⟩, ⟨169, true, (308201/1000000)⟩, ⟨148, true, (160319/500000)⟩, ⟨389, true, (342903/1000000)⟩, ⟨378, true, (38557/125000)⟩, ⟨139, true, (34219/100000)⟩, ⟨138, true, (354821/1000000)⟩, ⟨349, true, (354009/1000000)⟩, ⟨347, true, (297707/1000000)⟩, ⟨146, false, (145357/250000)⟩, ⟨78, true, (285059/1000000)⟩, ⟨18, true, (164021/500000)⟩, ⟨45, true, (62027/200000)⟩, ⟨39, true, (191531/500000)⟩, ⟨568, false, (387403/1000000)⟩, ⟨126, true, (202067/1000000)⟩, ⟨579, true, (19429/200000)⟩, ⟨368, true, (15307/125000)⟩, ⟨69, false, (162011/250000)⟩, ⟨56, false, (293623/500000)⟩, ⟨456, true, (126269/1000000)⟩, ⟨578, true, (39557/200000)⟩, ⟨357, false, (492343/1000000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (113491/1000000)⟩, ⟨357, true, (162487/1000000)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 32, 33, 34, 37, 39, 41, 42, 45, 49, 50, 51, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [55, 81, 14, 9, 16, 79, 48], ⟨137, true, (134711/1000000)⟩⟩, ⟨.polynomial 14, [15, 5, 14, 80, 64, 79, 52], ⟨789, true, (155413/1000000)⟩⟩, ⟨.polynomial 15, [13, 9, 66, 74, 17, 73, 47], ⟨136, true, (150221/1000000)⟩⟩, ⟨.polynomial 17, [59, 26, 78, 18, 24, 67, 41], ⟨16, true, (14941/100000)⟩⟩, ⟨.polynomial 60, [58, 27, 24, 68, 79, 67, 42], ⟨67, true, (21593/200000)⟩⟩, ⟨.polynomial 18, [65, 18, 60, 22, 17, 68, 44], ⟨478, true, (34287/250000)⟩⟩, ⟨.polynomial 61, [27, 32, 16, 85, 82, 37, 53], ⟨157, true, (94799/1000000)⟩⟩, ⟨.polynomial 19, [13, 62, 72, 19, 25, 63, 47], ⟨467, true, (51681/500000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (51681/500000)⟩, ⟨157, true, (94799/1000000)⟩, ⟨478, true, (34287/250000)⟩, ⟨67, true, (21593/200000)⟩, ⟨16, true, (14941/100000)⟩, ⟨136, true, (150221/1000000)⟩, ⟨789, true, (155413/1000000)⟩, ⟨137, true, (134711/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [86, 61, 10, 3, 12, 62, 55], ⟨567, true, (105171/1000000)⟩⟩, ⟨.polynomial 22, [16, 66, 81, 74, 44, 1, 51], ⟨267, true, (99173/1000000)⟩⟩, ⟨.polynomial 62, [91, 64, 46, 85, 89, 37, 34], ⟨37, true, (197019/1000000)⟩⟩, ⟨.polynomial 26, [7, 86, 67], ⟨18, true, (33541/100000)⟩⟩, ⟨.polynomial 63, [7, 87, 66], ⟨78, true, (58793/200000)⟩⟩, ⟨.polynomial 27, [19, 78, 5], ⟨347, true, (76671/250000)⟩⟩, ⟨.polynomial 29, [74, 6, 71], ⟨146, true, (144681/500000)⟩⟩, ⟨.polynomial 30, [75, 9, 70], ⟨148, true, (80787/250000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (80787/250000)⟩, ⟨146, true, (144681/500000)⟩, ⟨347, true, (76671/250000)⟩, ⟨78, true, (58793/200000)⟩, ⟨18, true, (33541/100000)⟩, ⟨37, true, (197019/1000000)⟩, ⟨267, true, (99173/1000000)⟩, ⟨567, true, (105171/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [4, 56], ⟨13, true, (120453/1000000)⟩⟩, ⟨.polynomial 34, [31, 49], ⟨358, true, (40001/250000)⟩⟩, ⟨.polynomial 64, [32, 59], ⟨357, true, (168479/1000000)⟩⟩, ⟨.polynomial 65, [30, 38], ⟨149, true, (133033/1000000)⟩⟩, ⟨.polynomial 36, [27], ⟨123, true, (114543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [70, 84, 29, 10, 99, 3, 23], ⟨578, true, (103853/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [51, 13, 17, 101, 98, 80, 33], ⟨179, true, (3177/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 1, 10, 102, 71], ⟨78, false, (575789/1000000)⟩⟩]
def state14 : List Endpoint := [⟨78, false, (575789/1000000)⟩, ⟨179, true, (3177/25000)⟩, ⟨578, true, (103853/500000)⟩, ⟨123, true, (114543/1000000)⟩, ⟨149, true, (133033/1000000)⟩, ⟨357, true, (168479/1000000)⟩, ⟨358, true, (40001/250000)⟩, ⟨13, true, (120453/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [72, 2, 11, 103, 28, 98], ⟨79, true, (116897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [73, 3, 12, 104, 77, 68, 91], ⟨347, false, (61149/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [74, 4, 13, 105, 76, 67], ⟨378, false, (216073/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [75, 5, 14, 106, 75], ⟨578, false, (48953/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 81, 3, 23, 50, 58, 89], ⟨457, true, (130161/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 82, 4, 24, 107, 29, 31], ⟨578, true, (13839/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 84, 105, 25, 52, 1, 92], ⟨456, true, (134073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 85, 106, 26, 105, 29], ⟨689, true, (27439/200000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (27439/200000)⟩, ⟨456, true, (134073/1000000)⟩, ⟨578, true, (13839/62500)⟩, ⟨457, true, (130161/1000000)⟩, ⟨578, false, (48953/100000)⟩, ⟨378, false, (216073/500000)⟩, ⟨347, false, (61149/100000)⟩, ⟨79, true, (116897/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨689, true, (27439/200000)⟩, ⟨456, true, (134073/1000000)⟩, ⟨578, true, (13839/62500)⟩, ⟨578, false, (48953/100000)⟩, ⟨378, false, (216073/500000)⟩, ⟨347, false, (61149/100000)⟩, ⟨79, true, (116897/1000000)⟩, ⟨179, true, (3177/25000)⟩, ⟨123, true, (114543/1000000)⟩, ⟨149, true, (133033/1000000)⟩, ⟨357, true, (168479/1000000)⟩, ⟨13, true, (120453/1000000)⟩, ⟨148, true, (80787/250000)⟩, ⟨146, true, (144681/500000)⟩, ⟨347, true, (76671/250000)⟩, ⟨78, true, (58793/200000)⟩, ⟨18, true, (33541/100000)⟩, ⟨37, true, (197019/1000000)⟩, ⟨267, true, (99173/1000000)⟩, ⟨467, true, (51681/500000)⟩, ⟨157, true, (94799/1000000)⟩, ⟨136, true, (150221/1000000)⟩, ⟨789, true, (155413/1000000)⟩, ⟨137, true, (134711/1000000)⟩, ⟨127, true, (71663/500000)⟩, ⟨359, true, (200367/1000000)⟩, ⟨59, true, (128987/1000000)⟩, ⟨489, true, (2059/15625)⟩, ⟨234, true, (114543/1000000)⟩, ⟨378, true, (38557/125000)⟩, ⟨146, false, (145357/250000)⟩, ⟨45, true, (62027/200000)⟩, ⟨126, true, (202067/1000000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 30, 31, 33, 35, 36, 37, 39, 46, 51, 54, 57, 61, 65, 66, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [45, 22, 6, 15, 31, 59, 58], ⟨457, true, (263/2000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [45, 14, 33, 69, 29, 65], ⟨346, true, (111451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [46, 15, 34, 70, 44, 38], ⟨169, false, (12221/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 22, 21, 71, 73, 66, 32], ⟨368, true, (1589/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 61, 27, 18, 29, 62, 59], ⟨579, true, (13049/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 24, 67, 3, 13, 74, 29], ⟨126, true, (207917/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [10, 57, 2, 68, 17, 80, 22], ⟨16, true, (6043/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 58, 3, 69, 46, 10], ⟨568, false, (378737/1000000)⟩⟩]
def state16 : List Endpoint := [⟨568, false, (378737/1000000)⟩, ⟨16, true, (6043/40000)⟩, ⟨126, true, (207917/1000000)⟩, ⟨579, true, (13049/125000)⟩, ⟨368, true, (1589/12500)⟩, ⟨169, false, (12221/25000)⟩, ⟨346, true, (111451/1000000)⟩, ⟨457, true, (263/2000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [38, 62, 27, 65, 72, 29], ⟨137, true, (67517/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [6, 59, 16, 63, 21, 65, 36], ⟨478, true, (144161/1000000)⟩⟩, ⟨.polynomial 38, [27, 16, 70], ⟨39, true, (101729/250000)⟩⟩, ⟨.polynomial 39, [88, 87, 10], ⟨45, true, (127/400)⟩⟩, ⟨.polynomial 0, [58, 88, 14], ⟨78, false, (562071/1000000)⟩⟩, ⟨.polynomial 40, [6, 85, 66], ⟨18, true, (13483/40000)⟩⟩, ⟨.polynomial 66, [82, 80, 15], ⟨245, true, (320073/1000000)⟩⟩, ⟨.polynomial 42, [59, 83, 9], ⟨146, false, (287789/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, false, (287789/500000)⟩, ⟨245, true, (320073/1000000)⟩, ⟨18, true, (13483/40000)⟩, ⟨78, false, (562071/1000000)⟩, ⟨45, true, (127/400)⟩, ⟨39, true, (101729/250000)⟩, ⟨478, true, (144161/1000000)⟩, ⟨137, true, (67517/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [14, 78, 35], ⟨347, true, (307813/1000000)⟩⟩, ⟨.polynomial 45, [38, 13, 70], ⟨138, true, (370341/1000000)⟩⟩, ⟨.polynomial 46, [9, 78, 25], ⟨139, true, (177557/500000)⟩⟩, ⟨.polynomial 47, [81, 15, 70], ⟨378, true, (1957/6250)⟩⟩, ⟨.polynomial 48, [16, 81, 20], ⟨389, true, (71463/200000)⟩⟩, ⟨.polynomial 49, [78, 11, 73], ⟨148, true, (330161/1000000)⟩⟩, ⟨.polynomial 50, [42, 24, 74], ⟨158, true, (409223/1000000)⟩⟩, ⟨.polynomial 51, [77, 30, 73], ⟨169, true, (7827/25000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (7827/25000)⟩, ⟨158, true, (409223/1000000)⟩, ⟨148, true, (330161/1000000)⟩, ⟨389, true, (71463/200000)⟩, ⟨378, true, (1957/6250)⟩, ⟨139, true, (177557/500000)⟩, ⟨138, true, (370341/1000000)⟩, ⟨347, true, (307813/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [76, 31, 46], ⟨189, true, (375493/1000000)⟩⟩, ⟨.polynomial 53, [100, 98, 51, 11, 70], ⟨15, true, (123241/1000000)⟩⟩, ⟨.polynomial 5, [34, 89, 96, 90, 64], ⟨234, true, (28673/250000)⟩⟩, ⟨.polynomial 6, [0, 40, 95, 91, 71], ⟨346, true, (223/2000)⟩⟩, ⟨.polynomial 54, [87, 37, 86, 6, 63], ⟨489, true, (70387/500000)⟩⟩, ⟨.polynomial 55, [17, 84, 3, 87, 64], ⟨59, true, (2679/20000)⟩⟩, ⟨.polynomial 67, [15, 85, 97, 88, 65], ⟨259, true, (100971/500000)⟩⟩, ⟨.polynomial 56, [90, 86, 89, 8, 66], ⟨589, true, (38159/250000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (38159/250000)⟩, ⟨259, true, (100971/500000)⟩, ⟨59, true, (2679/20000)⟩, ⟨489, true, (70387/500000)⟩, ⟨346, true, (223/2000)⟩, ⟨234, true, (28673/250000)⟩, ⟨15, true, (123241/1000000)⟩, ⟨189, true, (375493/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨589, true, (38159/250000)⟩, ⟨259, true, (100971/500000)⟩, ⟨59, true, (2679/20000)⟩, ⟨489, true, (70387/500000)⟩, ⟨346, true, (223/2000)⟩, ⟨234, true, (28673/250000)⟩, ⟨15, true, (123241/1000000)⟩, ⟨189, true, (375493/1000000)⟩, ⟨169, true, (7827/25000)⟩, ⟨148, true, (330161/1000000)⟩, ⟨389, true, (71463/200000)⟩, ⟨378, true, (1957/6250)⟩, ⟨139, true, (177557/500000)⟩, ⟨138, true, (370341/1000000)⟩, ⟨347, true, (307813/1000000)⟩, ⟨146, false, (287789/500000)⟩, ⟨18, true, (13483/40000)⟩, ⟨78, false, (562071/1000000)⟩, ⟨45, true, (127/400)⟩, ⟨39, true, (101729/250000)⟩, ⟨568, false, (378737/1000000)⟩, ⟨126, true, (207917/1000000)⟩, ⟨579, true, (13049/125000)⟩, ⟨368, true, (1589/12500)⟩, ⟨456, true, (134073/1000000)⟩, ⟨578, true, (13839/62500)⟩, ⟨123, true, (114543/1000000)⟩, ⟨357, true, (168479/1000000)⟩, ⟨78, true, (58793/200000)⟩, ⟨789, true, (155413/1000000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 26, 27, 28, 33, 34, 40, 42, 47, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [66, 51, 21, 54, 15], ⟨127, true, (2277/15625)⟩⟩, ⟨.polynomial 58, [72, 49, 70, 26, 18], ⟨568, true, (30293/200000)⟩⟩, ⟨.polynomial 68, [71, 31, 70, 50, 19], ⟨689, true, (140543/1000000)⟩⟩, ⟨.polynomial 59, [52, 77, 14, 9, 16, 75, 46], ⟨137, true, (17521/125000)⟩⟩, ⟨.polynomial 14, [15, 6, 14, 76, 61, 75, 49], ⟨789, true, (159401/1000000)⟩⟩, ⟨.polynomial 15, [13, 10, 63, 71, 17, 70, 45], ⟨136, true, (152283/1000000)⟩⟩, ⟨.polynomial 17, [56, 25, 75, 18, 22, 64, 40], ⟨16, true, (38977/250000)⟩⟩, ⟨.polynomial 60, [55, 26, 35, 65, 76, 64, 41], ⟨67, true, (28153/250000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (28153/250000)⟩, ⟨16, true, (38977/250000)⟩, ⟨136, true, (152283/1000000)⟩, ⟨789, true, (159401/1000000)⟩, ⟨137, true, (17521/125000)⟩, ⟨689, true, (140543/1000000)⟩, ⟨568, true, (30293/200000)⟩, ⟨127, true, (2277/15625)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [24, 30, 15, 80, 78, 33, 50], ⟨157, true, (103481/1000000)⟩⟩, ⟨.polynomial 19, [13, 58, 68, 18, 23, 59, 44], ⟨467, true, (106313/1000000)⟩⟩, ⟨.polynomial 21, [81, 57, 10, 2, 12, 58, 52], ⟨567, true, (107459/1000000)⟩⟩, ⟨.polynomial 22, [16, 62, 77, 70, 37, 1, 48], ⟨267, true, (99699/1000000)⟩⟩, ⟨.polynomial 62, [86, 60, 39, 81, 84, 35, 32], ⟨37, true, (12759/62500)⟩⟩, ⟨.polynomial 26, [6, 82, 63], ⟨18, true, (85477/250000)⟩⟩, ⟨.polynomial 63, [6, 83, 62], ⟨78, true, (74653/250000)⟩⟩, ⟨.polynomial 69, [84, 57, 12], ⟨69, false, (80369/125000)⟩⟩]
def state21 : List Endpoint := [⟨69, false, (80369/125000)⟩, ⟨78, true, (74653/250000)⟩, ⟨18, true, (85477/250000)⟩, ⟨37, true, (12759/62500)⟩, ⟨267, true, (99699/1000000)⟩, ⟨567, true, (107459/1000000)⟩, ⟨467, true, (106313/1000000)⟩, ⟨157, true, (103481/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [81, 4, 6], ⟨247, true, (74753/250000)⟩⟩, ⟨.polynomial 29, [71, 7, 68], ⟨146, true, (292313/1000000)⟩⟩, ⟨.polynomial 64, [29, 54], ⟨357, true, (171027/1000000)⟩⟩, ⟨.polynomial 65, [27, 34], ⟨149, true, (136929/1000000)⟩⟩, ⟨.polynomial 36, [25], ⟨123, true, (28673/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [51, 10, 13, 93, 91, 73, 29], ⟨179, true, (127853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [65, 47, 7, 94, 24, 90], ⟨79, true, (119271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [66, 48, 8, 95, 69, 61, 83], ⟨347, false, (609531/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, false, (609531/1000000)⟩, ⟨79, true, (119271/1000000)⟩, ⟨179, true, (127853/1000000)⟩, ⟨123, true, (28673/250000)⟩, ⟨149, true, (136929/1000000)⟩, ⟨357, true, (171027/1000000)⟩, ⟨146, true, (292313/1000000)⟩, ⟨247, true, (74753/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 49, 9, 96, 68, 60], ⟨378, false, (431983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [68, 50, 10, 97, 68], ⟨578, false, (484883/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 73, 3, 18, 44, 50, 81], ⟨457, true, (33273/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 74, 4, 19, 98, 25, 27], ⟨578, true, (46029/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [45, 76, 97, 20, 46, 1, 84], ⟨456, true, (136779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [46, 77, 98, 21, 97, 24], ⟨689, true, (141203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 25, 7, 15, 48, 86, 85], ⟨457, true, (33457/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 13, 52, 96, 36, 92], ⟨346, true, (55943/500000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (55943/500000)⟩, ⟨457, true, (33457/250000)⟩, ⟨689, true, (141203/1000000)⟩, ⟨456, true, (136779/1000000)⟩, ⟨578, true, (46029/200000)⟩, ⟨457, true, (33273/250000)⟩, ⟨578, false, (484883/1000000)⟩, ⟨378, false, (431983/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 14, 53, 97, 71, 65], ⟨169, false, (488097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [74, 87, 32, 16, 34, 88, 85], ⟨579, true, (104559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 24, 22, 99, 101, 94, 45], ⟨368, true, (127859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 25, 94, 3, 14, 101, 34], ⟨126, true, (208777/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 84, 1, 95, 72, 10], ⟨568, false, (376049/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [4, 84, 15, 88, 46, 90, 40], ⟨478, true, (14729/100000)⟩⟩, ⟨.polynomial 38, [25, 15, 95], ⟨39, true, (83283/200000)⟩⟩, ⟨.polynomial 39, [112, 111, 8], ⟨45, true, (79957/250000)⟩⟩]
def state24 : List Endpoint := [⟨45, true, (79957/250000)⟩, ⟨39, true, (83283/200000)⟩, ⟨478, true, (14729/100000)⟩, ⟨568, false, (376049/1000000)⟩, ⟨126, true, (208777/1000000)⟩, ⟨368, true, (127859/1000000)⟩, ⟨579, true, (104559/1000000)⟩, ⟨169, false, (488097/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨45, true, (79957/250000)⟩, ⟨39, true, (83283/200000)⟩, ⟨478, true, (14729/100000)⟩, ⟨568, false, (376049/1000000)⟩, ⟨126, true, (208777/1000000)⟩, ⟨368, true, (127859/1000000)⟩, ⟨579, true, (104559/1000000)⟩, ⟨346, true, (55943/500000)⟩, ⟨689, true, (141203/1000000)⟩, ⟨456, true, (136779/1000000)⟩, ⟨578, true, (46029/200000)⟩, ⟨179, true, (127853/1000000)⟩, ⟨123, true, (28673/250000)⟩, ⟨149, true, (136929/1000000)⟩, ⟨357, true, (171027/1000000)⟩, ⟨146, true, (292313/1000000)⟩, ⟨78, true, (74653/250000)⟩, ⟨18, true, (85477/250000)⟩, ⟨467, true, (106313/1000000)⟩, ⟨157, true, (103481/1000000)⟩, ⟨136, true, (152283/1000000)⟩, ⟨789, true, (159401/1000000)⟩, ⟨137, true, (17521/125000)⟩, ⟨59, true, (2679/20000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86439838850539/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 18, 19, 20, 21, 22, 25, 26, 30, 31, 34, 35, 36, 42, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [37, 66, 10], ⟨78, false, (11067/20000)⟩⟩, ⟨.polynomial 66, [60, 58, 10], ⟨245, true, (322779/1000000)⟩⟩, ⟨.polynomial 42, [37, 61, 6], ⟨146, false, (287359/500000)⟩⟩, ⟨.polynomial 43, [10, 56, 21], ⟨347, true, (311199/1000000)⟩⟩, ⟨.polynomial 45, [24, 9, 48], ⟨138, true, (186571/500000)⟩⟩, ⟨.polynomial 46, [27, 56, 16], ⟨139, true, (361021/1000000)⟩⟩, ⟨.polynomial 47, [59, 11, 48], ⟨378, true, (313859/1000000)⟩⟩, ⟨.polynomial 48, [12, 59, 15], ⟨389, true, (181031/500000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (181031/500000)⟩, ⟨378, true, (313859/1000000)⟩, ⟨139, true, (361021/1000000)⟩, ⟨138, true, (186571/500000)⟩, ⟨347, true, (311199/1000000)⟩, ⟨146, false, (287359/500000)⟩, ⟨245, true, (322779/1000000)⟩, ⟨78, false, (11067/20000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 49, [56, 10, 51], ⟨148, true, (33329/100000)⟩⟩, ⟨.polynomial 50, [28, 19, 52], ⟨158, true, (213313/500000)⟩⟩, ⟨.polynomial 51, [55, 21, 51], ⟨169, true, (313853/1000000)⟩⟩, ⟨.polynomial 52, [54, 22, 32], ⟨189, true, (190127/500000)⟩⟩, ⟨.polynomial 53, [77, 76, 35, 29, 48], ⟨15, true, (1967/15625)⟩⟩, ⟨.polynomial 5, [25, 67, 74, 68, 42], ⟨234, true, (114713/1000000)⟩⟩, ⟨.polynomial 6, [0, 29, 73, 69, 49], ⟨346, true, (111893/1000000)⟩⟩, ⟨.polynomial 71, [13, 28, 75, 64, 49], ⟨145, true, (62031/500000)⟩⟩]
def state26 : List Endpoint := [⟨145, true, (62031/500000)⟩, ⟨346, true, (111893/1000000)⟩, ⟨234, true, (114713/1000000)⟩, ⟨15, true, (1967/15625)⟩, ⟨189, true, (190127/500000)⟩, ⟨169, true, (313853/1000000)⟩, ⟨158, true, (213313/500000)⟩, ⟨148, true, (33329/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [66, 29, 65, 7, 42], ⟨489, true, (142909/1000000)⟩⟩, ⟨.polynomial 55, [17, 63, 4, 66, 43], ⟨59, true, (67731/500000)⟩⟩, ⟨.polynomial 67, [16, 64, 76, 67, 44], ⟨259, true, (50691/250000)⟩⟩, ⟨.polynomial 56, [69, 65, 68, 9, 45], ⟨589, true, (6317/40000)⟩⟩, ⟨.polynomial 57, [80, 65, 24, 68, 17], ⟨127, true, (73043/500000)⟩⟩, ⟨.polynomial 58, [86, 63, 84, 31, 20], ⟨568, true, (77659/500000)⟩⟩, ⟨.polynomial 68, [85, 43, 84, 64, 21], ⟨689, true, (35857/250000)⟩⟩, ⟨.polynomial 59, [66, 91, 16, 10, 18, 89, 60], ⟨137, true, (141517/1000000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (141517/1000000)⟩, ⟨689, true, (35857/250000)⟩, ⟨568, true, (77659/500000)⟩, ⟨127, true, (73043/500000)⟩, ⟨589, true, (6317/40000)⟩, ⟨259, true, (50691/250000)⟩, ⟨59, true, (67731/500000)⟩, ⟨489, true, (142909/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [17, 6, 16, 90, 75, 89, 63], ⟨789, true, (160559/1000000)⟩⟩, ⟨.polynomial 15, [14, 11, 77, 85, 19, 84, 59], ⟨136, true, (76509/500000)⟩⟩, ⟨.polynomial 17, [70, 27, 89, 20, 43, 78, 54], ⟨16, true, (158779/1000000)⟩⟩, ⟨.polynomial 60, [69, 28, 43, 79, 90, 78, 55], ⟨67, true, (114619/1000000)⟩⟩, ⟨.polynomial 61, [45, 34, 16, 94, 92, 38, 64], ⟨157, true, (105553/1000000)⟩⟩, ⟨.polynomial 19, [14, 72, 82, 20, 25, 73, 58], ⟨467, true, (107293/1000000)⟩⟩, ⟨.polynomial 21, [95, 71, 10, 2, 12, 72, 66], ⟨567, true, (108661/1000000)⟩⟩, ⟨.polynomial 22, [17, 76, 91, 84, 43, 1, 62], ⟨267, true, (99847/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (99847/1000000)⟩, ⟨567, true, (108661/1000000)⟩, ⟨467, true, (107293/1000000)⟩, ⟨157, true, (105553/1000000)⟩, ⟨67, true, (114619/1000000)⟩, ⟨16, true, (158779/1000000)⟩, ⟨136, true, (76509/500000)⟩, ⟨789, true, (160559/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [100, 74, 46, 95, 98, 37, 35], ⟨37, true, (12901/62500)⟩⟩, ⟨.polynomial 26, [6, 96, 77], ⟨18, true, (344779/1000000)⟩⟩, ⟨.polynomial 63, [6, 97, 76], ⟨78, true, (300619/1000000)⟩⟩, ⟨.polynomial 69, [98, 71, 12], ⟨69, false, (640067/1000000)⟩⟩, ⟨.polynomial 70, [95, 4, 6], ⟨247, true, (15007/50000)⟩⟩, ⟨.polynomial 29, [85, 7, 82], ⟨146, true, (293293/1000000)⟩⟩, ⟨.polynomial 64, [31, 68], ⟨357, true, (171431/1000000)⟩⟩, ⟨.polynomial 65, [28, 36], ⟨149, true, (137531/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (137531/1000000)⟩, ⟨357, true, (171431/1000000)⟩, ⟨146, true, (293293/1000000)⟩, ⟨247, true, (15007/50000)⟩, ⟨69, false, (640067/1000000)⟩, ⟨78, true, (300619/1000000)⟩, ⟨18, true, (344779/1000000)⟩, ⟨37, true, (12901/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨149, true, (137531/1000000)⟩, ⟨357, true, (171431/1000000)⟩, ⟨146, true, (293293/1000000)⟩, ⟨247, true, (15007/50000)⟩, ⟨69, false, (640067/1000000)⟩, ⟨78, true, (300619/1000000)⟩, ⟨18, true, (344779/1000000)⟩, ⟨37, true, (12901/62500)⟩, ⟨267, true, (99847/1000000)⟩, ⟨567, true, (108661/1000000)⟩, ⟨467, true, (107293/1000000)⟩, ⟨157, true, (105553/1000000)⟩, ⟨67, true, (114619/1000000)⟩, ⟨136, true, (76509/500000)⟩, ⟨789, true, (160559/1000000)⟩, ⟨137, true, (141517/1000000)⟩, ⟨568, true, (77659/500000)⟩, ⟨127, true, (73043/500000)⟩, ⟨589, true, (6317/40000)⟩, ⟨259, true, (50691/250000)⟩, ⟨59, true, (67731/500000)⟩, ⟨489, true, (142909/1000000)⟩, ⟨145, true, (62031/500000)⟩, ⟨234, true, (114713/1000000)⟩, ⟨169, true, (313853/1000000)⟩, ⟨148, true, (33329/100000)⟩, ⟨378, true, (313859/1000000)⟩, ⟨146, false, (287359/500000)⟩, ⟨78, false, (11067/20000)⟩, ⟨45, true, (79957/250000)⟩, ⟨126, true, (208777/1000000)⟩, ⟨456, true, (136779/1000000)⟩, ⟨578, true, (46029/200000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 33, 37, 39, 40, 44, 49, 50, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 36, [23], ⟨123, true, (114713/1000000)⟩⟩, ⟨.polynomial 37, [23], ⟨134, false, (437969/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [35, 11, 14, 75, 73, 56, 26], ⟨179, true, (5119/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [48, 35, 8, 76, 23, 72], ⟨79, true, (120097/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [49, 36, 9, 77, 52, 44, 66], ⟨347, false, (121737/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 37, 10, 78, 51, 44], ⟨378, false, (431913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [51, 38, 11, 79, 51], ⟨578, false, (120719/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 56, 3, 19, 36, 38, 64], ⟨457, true, (134171/1000000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (134171/1000000)⟩, ⟨578, false, (120719/250000)⟩, ⟨378, false, (431913/1000000)⟩, ⟨347, false, (121737/200000)⟩, ⟨79, true, (120097/1000000)⟩, ⟨179, true, (5119/40000)⟩, ⟨134, false, (437969/500000)⟩, ⟨123, true, (114713/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 57, 4, 20, 80, 24, 26], ⟨578, true, (234053/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [37, 59, 79, 21, 38, 1, 67], ⟨456, true, (138041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [38, 60, 80, 22, 79, 24], ⟨689, true, (143623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 25, 7, 16, 40, 69, 68], ⟨457, true, (134551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 14, 42, 78, 35, 75], ⟨346, true, (112021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 15, 43, 79, 54, 49], ⟨169, false, (121997/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 70, 31, 17, 33, 71, 68], ⟨579, true, (52323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 25, 23, 81, 83, 77, 41], ⟨368, true, (15997/125000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (15997/125000)⟩, ⟨579, true, (52323/500000)⟩, ⟨169, false, (121997/250000)⟩, ⟨346, true, (112021/1000000)⟩, ⟨457, true, (134551/1000000)⟩, ⟨689, true, (143623/1000000)⟩, ⟨456, true, (138041/1000000)⟩, ⟨578, true, (234053/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 26, 77, 3, 15, 83, 33], ⟨126, true, (41799/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 67, 1, 78, 56, 10], ⟨568, false, (374889/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [45, 71, 28, 74, 85, 1], ⟨127, true, (146121/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 68, 16, 72, 44, 74, 40], ⟨478, true, (29661/200000)⟩⟩, ⟨.polynomial 38, [27, 16, 79], ⟨39, true, (419513/1000000)⟩⟩, ⟨.polynomial 39, [95, 94, 9], ⟨45, true, (320551/1000000)⟩⟩, ⟨.polynomial 0, [67, 95, 13], ⟨78, false, (274721/500000)⟩⟩, ⟨.polynomial 66, [89, 88, 13], ⟨245, true, (324041/1000000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (324041/1000000)⟩, ⟨78, false, (274721/500000)⟩, ⟨45, true, (320551/1000000)⟩, ⟨39, true, (419513/1000000)⟩, ⟨478, true, (29661/200000)⟩, ⟨127, true, (146121/1000000)⟩, ⟨568, false, (374889/1000000)⟩, ⟨126, true, (41799/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [67, 90, 7], ⟨146, false, (1149/2000)⟩⟩, ⟨.polynomial 72, [89, 6, 36], ⟨125, true, (172337/500000)⟩⟩, ⟨.polynomial 43, [13, 87, 36], ⟨347, true, (156157/500000)⟩⟩, ⟨.polynomial 45, [40, 11, 79], ⟨138, true, (186997/500000)⟩⟩, ⟨.polynomial 46, [43, 87, 25], ⟨139, true, (90623/250000)⟩⟩, ⟨.polynomial 47, [90, 13, 79], ⟨378, true, (39247/125000)⟩⟩, ⟨.polynomial 48, [14, 90, 19], ⟨389, true, (364599/1000000)⟩⟩, ⟨.polynomial 49, [87, 11, 82], ⟨148, true, (66861/200000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (66861/200000)⟩, ⟨389, true, (364599/1000000)⟩, ⟨378, true, (39247/125000)⟩, ⟨139, true, (90623/250000)⟩, ⟨138, true, (186997/500000)⟩, ⟨347, true, (156157/500000)⟩, ⟨125, true, (172337/500000)⟩, ⟨146, false, (1149/2000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨148, true, (66861/200000)⟩, ⟨389, true, (364599/1000000)⟩, ⟨378, true, (39247/125000)⟩, ⟨139, true, (90623/250000)⟩, ⟨138, true, (186997/500000)⟩, ⟨347, true, (156157/500000)⟩, ⟨125, true, (172337/500000)⟩, ⟨146, false, (1149/2000)⟩, ⟨245, true, (324041/1000000)⟩, ⟨78, false, (274721/500000)⟩, ⟨45, true, (320551/1000000)⟩, ⟨39, true, (419513/1000000)⟩, ⟨568, false, (374889/1000000)⟩, ⟨126, true, (41799/200000)⟩, ⟨368, true, (15997/125000)⟩, ⟨579, true, (52323/500000)⟩, ⟨456, true, (138041/1000000)⟩, ⟨578, true, (234053/1000000)⟩, ⟨179, true, (5119/40000)⟩, ⟨134, false, (437969/500000)⟩, ⟨123, true, (114713/1000000)⟩, ⟨149, true, (137531/1000000)⟩, ⟨357, true, (171431/1000000)⟩, ⟨146, true, (293293/1000000)⟩, ⟨78, true, (300619/1000000)⟩, ⟨18, true, (344779/1000000)⟩, ⟨157, true, (105553/1000000)⟩, ⟨789, true, (160559/1000000)⟩, ⟨59, true, (67731/500000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 22, 23, 29, 30, 31, 32, 33, 34, 37, 38, 43, 46, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [26, 17, 47], ⟨158, true, (216303/500000)⟩⟩, ⟨.polynomial 51, [50, 19, 46], ⟨169, true, (12559/40000)⟩⟩, ⟨.polynomial 52, [49, 20, 29], ⟨189, true, (190767/500000)⟩⟩, ⟨.polynomial 53, [71, 70, 31, 28, 43], ⟨15, true, (63461/500000)⟩⟩, ⟨.polynomial 5, [24, 62, 68, 63, 38], ⟨234, true, (28679/250000)⟩⟩, ⟨.polynomial 6, [0, 28, 67, 64, 44], ⟨346, true, (56011/500000)⟩⟩, ⟨.polynomial 71, [14, 27, 69, 59, 44], ⟨145, true, (124481/1000000)⟩⟩, ⟨.polynomial 54, [61, 28, 60, 7, 38], ⟨489, true, (143401/1000000)⟩⟩]
def state34 : List Endpoint := [⟨489, true, (143401/1000000)⟩, ⟨145, true, (124481/1000000)⟩, ⟨346, true, (56011/500000)⟩, ⟨234, true, (28679/250000)⟩, ⟨15, true, (63461/500000)⟩, ⟨189, true, (190767/500000)⟩, ⟨169, true, (12559/40000)⟩, ⟨158, true, (216303/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [18, 58, 4, 61, 39], ⟨59, true, (33999/250000)⟩⟩, ⟨.polynomial 67, [17, 59, 15, 62, 40], ⟨259, true, (50809/250000)⟩⟩, ⟨.polynomial 56, [64, 60, 63, 9, 41], ⟨589, true, (159743/1000000)⟩⟩, ⟨.polynomial 57, [74, 60, 24, 63, 18], ⟨127, true, (2284/15625)⟩⟩, ⟨.polynomial 58, [80, 58, 78, 29, 21], ⟨568, true, (39271/250000)⟩⟩, ⟨.polynomial 68, [79, 40, 78, 59, 22], ⟨689, true, (36161/250000)⟩⟩, ⟨.polynomial 59, [61, 85, 16, 10, 18, 83, 55], ⟨137, true, (28399/200000)⟩⟩, ⟨.polynomial 14, [17, 6, 16, 84, 70, 83, 58], ⟨789, true, (80519/500000)⟩⟩]
def state35 : List Endpoint := [⟨789, true, (80519/500000)⟩, ⟨137, true, (28399/200000)⟩, ⟨689, true, (36161/250000)⟩, ⟨568, true, (39271/250000)⟩, ⟨127, true, (2284/15625)⟩, ⟨589, true, (159743/1000000)⟩, ⟨259, true, (50809/250000)⟩, ⟨59, true, (33999/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [14, 11, 72, 79, 19, 78, 54], ⟨136, true, (153191/1000000)⟩⟩, ⟨.polynomial 17, [65, 28, 83, 20, 42, 73, 50], ⟨16, true, (31967/200000)⟩⟩, ⟨.polynomial 60, [64, 29, 42, 74, 84, 73, 51], ⟨67, true, (115343/1000000)⟩⟩, ⟨.polynomial 61, [44, 34, 16, 88, 86, 36, 59], ⟨157, true, (1331/12500)⟩⟩, ⟨.polynomial 19, [14, 67, 77, 20, 25, 68, 54], ⟨467, true, (107613/1000000)⟩⟩, ⟨.polynomial 21, [89, 66, 10, 2, 12, 67, 61], ⟨567, true, (109087/1000000)⟩⟩, ⟨.polynomial 22, [17, 71, 85, 79, 42, 1, 41], ⟨267, true, (19991/200000)⟩⟩, ⟨.polynomial 62, [94, 69, 45, 89, 92, 37, 35], ⟨37, true, (12949/62500)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (12949/62500)⟩, ⟨267, true, (19991/200000)⟩, ⟨567, true, (109087/1000000)⟩, ⟨467, true, (107613/1000000)⟩, ⟨157, true, (1331/12500)⟩, ⟨67, true, (115343/1000000)⟩, ⟨16, true, (31967/200000)⟩, ⟨136, true, (153191/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [6, 90, 72], ⟨18, true, (69167/200000)⟩⟩, ⟨.polynomial 63, [6, 91, 71], ⟨78, true, (301343/1000000)⟩⟩, ⟨.polynomial 69, [92, 66, 12], ⟨69, false, (638851/1000000)⟩⟩, ⟨.polynomial 70, [89, 4, 6], ⟨247, true, (37571/125000)⟩⟩, ⟨.polynomial 29, [80, 7, 77], ⟨146, true, (293613/1000000)⟩⟩, ⟨.polynomial 64, [31, 64], ⟨357, true, (34299/200000)⟩⟩, ⟨.polynomial 65, [28, 37], ⟨149, true, (137651/1000000)⟩⟩, ⟨.polynomial 36, [26], ⟨123, true, (28679/250000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (28679/250000)⟩, ⟨149, true, (137651/1000000)⟩, ⟨357, true, (34299/200000)⟩, ⟨146, true, (293613/1000000)⟩, ⟨247, true, (37571/125000)⟩, ⟨69, false, (638851/1000000)⟩, ⟨78, true, (301343/1000000)⟩, ⟨18, true, (69167/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [25], ⟨134, false, (875519/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [62, 11, 14, 102, 100, 83, 31], ⟨179, true, (25599/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [75, 51, 8, 103, 25, 99], ⟨79, true, (15049/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [76, 52, 9, 104, 79, 71, 93], ⟨347, false, (30419/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [77, 53, 10, 105, 78, 71], ⟨378, false, (431887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [78, 54, 11, 106, 78], ⟨578, false, (60269/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [11, 83, 3, 19, 48, 54, 91], ⟨457, true, (134613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [12, 84, 4, 20, 107, 26, 28], ⟨578, true, (9429/40000)⟩⟩]
def state38 : List Endpoint := [⟨578, true, (9429/40000)⟩, ⟨457, true, (134613/1000000)⟩, ⟨578, false, (60269/125000)⟩, ⟨378, false, (431887/1000000)⟩, ⟨347, false, (30419/50000)⟩, ⟨79, true, (15049/125000)⟩, ⟨179, true, (25599/200000)⟩, ⟨134, false, (875519/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨578, true, (9429/40000)⟩, ⟨457, true, (134613/1000000)⟩, ⟨578, false, (60269/125000)⟩, ⟨378, false, (431887/1000000)⟩, ⟨347, false, (30419/50000)⟩, ⟨79, true, (15049/125000)⟩, ⟨179, true, (25599/200000)⟩, ⟨134, false, (875519/1000000)⟩, ⟨123, true, (28679/250000)⟩, ⟨149, true, (137651/1000000)⟩, ⟨357, true, (34299/200000)⟩, ⟨146, true, (293613/1000000)⟩, ⟨247, true, (37571/125000)⟩, ⟨78, true, (301343/1000000)⟩, ⟨18, true, (69167/200000)⟩, ⟨37, true, (12949/62500)⟩, ⟨267, true, (19991/200000)⟩, ⟨467, true, (107613/1000000)⟩, ⟨157, true, (1331/12500)⟩, ⟨67, true, (115343/1000000)⟩, ⟨136, true, (153191/1000000)⟩, ⟨789, true, (80519/500000)⟩, ⟨137, true, (28399/200000)⟩, ⟨127, true, (2284/15625)⟩, ⟨259, true, (50809/250000)⟩, ⟨59, true, (33999/250000)⟩, ⟨489, true, (143401/1000000)⟩, ⟨234, true, (28679/250000)⟩, ⟨148, true, (66861/200000)⟩, ⟨378, true, (39247/125000)⟩, ⟨146, false, (1149/2000)⟩, ⟨78, false, (274721/500000)⟩, ⟨45, true, (320551/1000000)⟩, ⟨126, true, (41799/200000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 28, 30, 31, 32, 35, 40, 42, 47, 49, 50, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [31, 51, 71, 19, 32, 1, 59], ⟨456, true, (138559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [32, 52, 72, 20, 71, 22], ⟨689, true, (5789/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [47, 23, 7, 15, 34, 61, 60], ⟨457, true, (134807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [47, 14, 36, 70, 30, 67], ⟨346, true, (1751/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [48, 15, 37, 71, 46, 41], ⟨169, false, (12199/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 62, 28, 17, 29, 63, 60], ⟨579, true, (13087/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [41, 23, 22, 73, 75, 69, 35], ⟨368, true, (25599/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 24, 69, 3, 15, 75, 30], ⟨126, true, (209063/1000000)⟩⟩]
def state39 : List Endpoint := [⟨126, true, (209063/1000000)⟩, ⟨368, true, (25599/200000)⟩, ⟨579, true, (13087/125000)⟩, ⟨169, false, (12199/25000)⟩, ⟨346, true, (1751/15625)⟩, ⟨457, true, (134807/1000000)⟩, ⟨689, true, (5789/40000)⟩, ⟨456, true, (138559/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [11, 59, 1, 70, 48, 10], ⟨568, false, (37447/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [39, 63, 26, 66, 77, 1], ⟨127, true, (146187/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 60, 16, 64, 38, 66, 36], ⟨478, true, (37149/250000)⟩⟩, ⟨.polynomial 38, [26, 16, 71], ⟨39, true, (13143/31250)⟩⟩, ⟨.polynomial 39, [87, 86, 9], ⟨45, true, (320807/1000000)⟩⟩, ⟨.polynomial 0, [59, 87, 13], ⟨78, false, (54777/100000)⟩⟩, ⟨.polynomial 66, [81, 80, 13], ⟨245, true, (324559/1000000)⟩⟩, ⟨.polynomial 42, [59, 82, 7], ⟨146, false, (17951/31250)⟩⟩]
def state40 : List Endpoint := [⟨146, false, (17951/31250)⟩, ⟨245, true, (324559/1000000)⟩, ⟨78, false, (54777/100000)⟩, ⟨45, true, (320807/1000000)⟩, ⟨39, true, (13143/31250)⟩, ⟨478, true, (37149/250000)⟩, ⟨127, true, (146187/1000000)⟩, ⟨568, false, (37447/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [81, 6, 34], ⟨125, true, (345667/1000000)⟩⟩, ⟨.polynomial 43, [13, 79, 34], ⟨347, true, (312677/1000000)⟩⟩, ⟨.polynomial 45, [38, 11, 71], ⟨138, true, (187093/500000)⟩⟩, ⟨.polynomial 46, [41, 79, 25], ⟨139, true, (36299/100000)⟩⟩, ⟨.polynomial 47, [82, 13, 71], ⟨378, true, (62799/200000)⟩⟩, ⟨.polynomial 48, [14, 82, 19], ⟨389, true, (9143/25000)⟩⟩, ⟨.polynomial 49, [79, 11, 74], ⟨148, true, (83649/250000)⟩⟩, ⟨.polynomial 50, [41, 23, 75], ⟨158, true, (87041/200000)⟩⟩]
def state41 : List Endpoint := [⟨158, true, (87041/200000)⟩, ⟨148, true, (83649/250000)⟩, ⟨389, true, (9143/25000)⟩, ⟨378, true, (62799/200000)⟩, ⟨139, true, (36299/100000)⟩, ⟨138, true, (187093/500000)⟩, ⟨347, true, (312677/1000000)⟩, ⟨125, true, (345667/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [78, 30, 74], ⟨169, true, (62799/200000)⟩⟩, ⟨.polynomial 52, [77, 31, 46], ⟨189, true, (382033/1000000)⟩⟩, ⟨.polynomial 53, [99, 98, 51, 40, 71], ⟨15, true, (25459/200000)⟩⟩, ⟨.polynomial 5, [35, 90, 96, 91, 66], ⟨234, true, (114717/1000000)⟩⟩, ⟨.polynomial 6, [0, 39, 95, 92, 72], ⟨346, true, (22413/200000)⟩⟩, ⟨.polynomial 71, [14, 38, 97, 87, 72], ⟨145, true, (124607/1000000)⟩⟩, ⟨.polynomial 54, [89, 39, 88, 7, 66], ⟨489, true, (71763/500000)⟩⟩, ⟨.polynomial 55, [18, 86, 4, 89, 67], ⟨59, true, (136187/1000000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (136187/1000000)⟩, ⟨489, true, (71763/500000)⟩, ⟨145, true, (124607/1000000)⟩, ⟨346, true, (22413/200000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨15, true, (25459/200000)⟩, ⟨189, true, (382033/1000000)⟩, ⟨169, true, (62799/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨59, true, (136187/1000000)⟩, ⟨489, true, (71763/500000)⟩, ⟨145, true, (124607/1000000)⟩, ⟨346, true, (22413/200000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨15, true, (25459/200000)⟩, ⟨189, true, (382033/1000000)⟩, ⟨169, true, (62799/200000)⟩, ⟨158, true, (87041/200000)⟩, ⟨148, true, (83649/250000)⟩, ⟨389, true, (9143/25000)⟩, ⟨378, true, (62799/200000)⟩, ⟨139, true, (36299/100000)⟩, ⟨138, true, (187093/500000)⟩, ⟨347, true, (312677/1000000)⟩, ⟨125, true, (345667/1000000)⟩, ⟨146, false, (17951/31250)⟩, ⟨245, true, (324559/1000000)⟩, ⟨78, false, (54777/100000)⟩, ⟨45, true, (320807/1000000)⟩, ⟨39, true, (13143/31250)⟩, ⟨568, false, (37447/100000)⟩, ⟨126, true, (209063/1000000)⟩, ⟨368, true, (25599/200000)⟩, ⟨579, true, (13087/125000)⟩, ⟨457, true, (134807/1000000)⟩, ⟨578, true, (9429/40000)⟩, ⟨134, false, (875519/1000000)⟩, ⟨123, true, (28679/250000)⟩, ⟨357, true, (34299/200000)⟩, ⟨78, true, (301343/1000000)⟩, ⟨18, true, (69167/200000)⟩, ⟨789, true, (80519/500000)⟩, ⟨56, false, (293623/500000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 32, 39, 40, 42, 45, 46, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [17, 54, 15, 57, 35], ⟨259, true, (12731/62500)⟩⟩, ⟨.polynomial 56, [59, 55, 58, 9, 36], ⟨589, true, (40133/250000)⟩⟩, ⟨.polynomial 57, [69, 55, 24, 58, 18], ⟨127, true, (29241/200000)⟩⟩, ⟨.polynomial 58, [75, 53, 73, 29, 21], ⟨568, true, (19731/125000)⟩⟩, ⟨.polynomial 68, [74, 36, 73, 54, 22], ⟨689, true, (145167/1000000)⟩⟩, ⟨.polynomial 59, [56, 80, 16, 10, 18, 78, 50], ⟨137, true, (17769/125000)⟩⟩, ⟨.polynomial 14, [17, 6, 16, 79, 65, 78, 53], ⟨789, true, (40307/250000)⟩⟩, ⟨.polynomial 15, [14, 11, 67, 74, 19, 73, 49], ⟨136, true, (153247/1000000)⟩⟩]
def state43 : List Endpoint := [⟨136, true, (153247/1000000)⟩, ⟨789, true, (40307/250000)⟩, ⟨137, true, (17769/125000)⟩, ⟨689, true, (145167/1000000)⟩, ⟨568, true, (19731/125000)⟩, ⟨127, true, (29241/200000)⟩, ⟨589, true, (40133/250000)⟩, ⟨259, true, (12731/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 17, [60, 28, 78, 20, 39, 68, 45], ⟨16, true, (80103/500000)⟩⟩, ⟨.polynomial 60, [59, 29, 39, 69, 79, 68, 46], ⟨67, true, (28899/250000)⟩⟩, ⟨.polynomial 61, [41, 34, 16, 83, 81, 36, 54], ⟨157, true, (13357/125000)⟩⟩, ⟨.polynomial 19, [14, 62, 72, 20, 25, 63, 49], ⟨467, true, (1683/15625)⟩⟩, ⟨.polynomial 21, [84, 61, 10, 2, 12, 62, 56], ⟨567, true, (54629/500000)⟩⟩, ⟨.polynomial 22, [17, 66, 80, 74, 41, 1, 40], ⟨267, true, (100017/1000000)⟩⟩, ⟨.polynomial 62, [89, 64, 43, 84, 87, 37, 35], ⟨37, true, (51859/250000)⟩⟩, ⟨.polynomial 26, [6, 85, 67], ⟨18, true, (173103/500000)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (173103/500000)⟩, ⟨37, true, (51859/250000)⟩, ⟨267, true, (100017/1000000)⟩, ⟨567, true, (54629/500000)⟩, ⟨467, true, (1683/15625)⟩, ⟨157, true, (13357/125000)⟩, ⟨67, true, (28899/250000)⟩, ⟨16, true, (80103/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [6, 86, 66], ⟨78, true, (75399/250000)⟩⟩, ⟨.polynomial 69, [87, 61, 12], ⟨69, false, (79791/125000)⟩⟩, ⟨.polynomial 70, [84, 4, 6], ⟨247, true, (300729/1000000)⟩⟩, ⟨.polynomial 29, [75, 7, 72], ⟨146, true, (18357/62500)⟩⟩, ⟨.polynomial 64, [31, 59], ⟨357, true, (34301/200000)⟩⟩, ⟨.polynomial 65, [28, 37], ⟨149, true, (137681/1000000)⟩⟩, ⟨.polynomial 36, [26], ⟨123, true, (114717/1000000)⟩⟩, ⟨.polynomial 37, [25], ⟨134, false, (875393/1000000)⟩⟩]
def state45 : List Endpoint := [⟨134, false, (875393/1000000)⟩, ⟨123, true, (114717/1000000)⟩, ⟨149, true, (137681/1000000)⟩, ⟨357, true, (34301/200000)⟩, ⟨146, true, (18357/62500)⟩, ⟨247, true, (300729/1000000)⟩, ⟨69, false, (79791/125000)⟩, ⟨78, true, (75399/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 11, 14, 97, 95, 78, 31], ⟨179, true, (63999/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [70, 51, 8, 98, 25, 94], ⟨79, true, (120497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [71, 52, 9, 99, 74, 66, 88], ⟨347, false, (608273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [72, 53, 10, 100, 73, 66], ⟨378, false, (215939/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [73, 54, 11, 101, 73], ⟨578, false, (481899/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 78, 3, 19, 101, 25, 27], ⟨578, true, (236447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [48, 80, 100, 20, 49, 55, 88], ⟨456, true, (69387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [49, 81, 101, 21, 100, 24], ⟨689, true, (363/2500)⟩⟩]
def state46 : List Endpoint := [⟨689, true, (363/2500)⟩, ⟨456, true, (69387/500000)⟩, ⟨578, true, (236447/1000000)⟩, ⟨578, false, (481899/1000000)⟩, ⟨378, false, (215939/500000)⟩, ⟨347, false, (608273/1000000)⟩, ⟨79, true, (120497/1000000)⟩, ⟨179, true, (63999/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨689, true, (363/2500)⟩, ⟨456, true, (69387/500000)⟩, ⟨578, true, (236447/1000000)⟩, ⟨578, false, (481899/1000000)⟩, ⟨378, false, (215939/500000)⟩, ⟨347, false, (608273/1000000)⟩, ⟨79, true, (120497/1000000)⟩, ⟨179, true, (63999/500000)⟩, ⟨134, false, (875393/1000000)⟩, ⟨123, true, (114717/1000000)⟩, ⟨149, true, (137681/1000000)⟩, ⟨357, true, (34301/200000)⟩, ⟨146, true, (18357/62500)⟩, ⟨247, true, (300729/1000000)⟩, ⟨78, true, (75399/250000)⟩, ⟨18, true, (173103/500000)⟩, ⟨37, true, (51859/250000)⟩, ⟨267, true, (100017/1000000)⟩, ⟨467, true, (1683/15625)⟩, ⟨157, true, (13357/125000)⟩, ⟨136, true, (153247/1000000)⟩, ⟨789, true, (40307/250000)⟩, ⟨137, true, (17769/125000)⟩, ⟨127, true, (29241/200000)⟩, ⟨259, true, (12731/62500)⟩, ⟨59, true, (136187/1000000)⟩, ⟨489, true, (71763/500000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨148, true, (83649/250000)⟩, ⟨378, true, (62799/200000)⟩, ⟨146, false, (17951/31250)⟩, ⟨45, true, (320807/1000000)⟩, ⟨126, true, (209063/1000000)⟩, ⟨247, false, (293623/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 24, 25, 26, 29, 31, 32, 33, 36, 41, 43, 48, 51, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [43, 21, 6, 14, 31, 57, 56], ⟨457, true, (16863/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [43, 13, 33, 66, 28, 63], ⟨346, true, (56039/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [44, 14, 34, 67, 42, 37], ⟨169, false, (487951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 58, 26, 16, 27, 59, 56], ⟨579, true, (20949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 22, 21, 69, 71, 65, 33], ⟨368, true, (63999/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 23, 65, 3, 14, 71, 28], ⟨126, true, (104543/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 55, 1, 66, 44, 9], ⟨568, false, (93581/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [37, 59, 25, 62, 73, 1], ⟨127, true, (4569/31250)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (4569/31250)⟩, ⟨568, false, (93581/250000)⟩, ⟨126, true, (104543/500000)⟩, ⟨368, true, (63999/500000)⟩, ⟨579, true, (20949/200000)⟩, ⟨169, false, (487951/1000000)⟩, ⟨346, true, (56039/500000)⟩, ⟨457, true, (16863/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [5, 56, 15, 60, 36, 62, 34], ⟨478, true, (37169/250000)⟩⟩, ⟨.polynomial 38, [25, 15, 67], ⟨39, true, (420933/1000000)⟩⟩, ⟨.polynomial 39, [83, 82, 9], ⟨45, true, (40113/125000)⟩⟩, ⟨.polynomial 0, [55, 83, 13], ⟨78, false, (68381/125000)⟩⟩, ⟨.polynomial 66, [77, 76, 13], ⟨245, true, (162387/500000)⟩⟩, ⟨.polynomial 42, [55, 78, 7], ⟨146, false, (574409/1000000)⟩⟩, ⟨.polynomial 72, [77, 6, 33], ⟨125, true, (21629/62500)⟩⟩, ⟨.polynomial 43, [13, 75, 33], ⟨347, true, (31279/100000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (31279/100000)⟩, ⟨125, true, (21629/62500)⟩, ⟨146, false, (574409/1000000)⟩, ⟨245, true, (162387/500000)⟩, ⟨78, false, (68381/125000)⟩, ⟨45, true, (40113/125000)⟩, ⟨39, true, (420933/1000000)⟩, ⟨478, true, (37169/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [36, 11, 67], ⟨138, true, (74849/200000)⟩⟩, ⟨.polynomial 46, [39, 75, 24], ⟨139, true, (7263/20000)⟩⟩, ⟨.polynomial 47, [78, 13, 67], ⟨378, true, (156999/500000)⟩⟩, ⟨.polynomial 48, [14, 78, 19], ⟨389, true, (183099/500000)⟩⟩, ⟨.polynomial 49, [75, 11, 70], ⟨148, true, (83669/250000)⟩⟩, ⟨.polynomial 50, [40, 23, 71], ⟨158, true, (436303/1000000)⟩⟩, ⟨.polynomial 51, [74, 29, 70], ⟨169, true, (156999/500000)⟩⟩, ⟨.polynomial 52, [73, 30, 44], ⟨189, true, (191113/500000)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (191113/500000)⟩, ⟨169, true, (156999/500000)⟩, ⟨158, true, (436303/1000000)⟩, ⟨148, true, (83669/250000)⟩, ⟨389, true, (183099/500000)⟩, ⟨378, true, (156999/500000)⟩, ⟨139, true, (7263/20000)⟩, ⟨138, true, (74849/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 53, [95, 94, 49, 39, 67], ⟨15, true, (31857/250000)⟩⟩, ⟨.polynomial 54, [82, 35, 81, 4, 59], ⟨489, true, (143559/1000000)⟩⟩, ⟨.polynomial 55, [15, 79, 1, 82, 60], ⟨59, true, (136257/1000000)⟩⟩, ⟨.polynomial 67, [14, 80, 12, 83, 61], ⟨259, true, (101941/500000)⟩⟩, ⟨.polynomial 56, [85, 81, 84, 6, 62], ⟨589, true, (80433/500000)⟩⟩, ⟨.polynomial 57, [95, 81, 23, 84, 15], ⟨127, true, (73107/500000)⟩⟩, ⟨.polynomial 58, [101, 79, 99, 32, 18], ⟨568, true, (158179/1000000)⟩⟩, ⟨.polynomial 68, [100, 52, 99, 80, 19], ⟨689, true, (145391/1000000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (145391/1000000)⟩, ⟨568, true, (158179/1000000)⟩, ⟨127, true, (73107/500000)⟩, ⟨589, true, (80433/500000)⟩, ⟨259, true, (101941/500000)⟩, ⟨59, true, (136257/1000000)⟩, ⟨489, true, (143559/1000000)⟩, ⟨15, true, (31857/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨689, true, (145391/1000000)⟩, ⟨568, true, (158179/1000000)⟩, ⟨127, true, (73107/500000)⟩, ⟨589, true, (80433/500000)⟩, ⟨259, true, (101941/500000)⟩, ⟨59, true, (136257/1000000)⟩, ⟨489, true, (143559/1000000)⟩, ⟨15, true, (31857/250000)⟩, ⟨189, true, (191113/500000)⟩, ⟨169, true, (156999/500000)⟩, ⟨148, true, (83669/250000)⟩, ⟨389, true, (183099/500000)⟩, ⟨378, true, (156999/500000)⟩, ⟨139, true, (7263/20000)⟩, ⟨138, true, (74849/200000)⟩, ⟨347, true, (31279/100000)⟩, ⟨146, false, (574409/1000000)⟩, ⟨78, false, (68381/125000)⟩, ⟨45, true, (40113/125000)⟩, ⟨39, true, (420933/1000000)⟩, ⟨568, false, (93581/250000)⟩, ⟨126, true, (104543/500000)⟩, ⟨368, true, (63999/500000)⟩, ⟨579, true, (20949/200000)⟩, ⟨346, true, (56039/500000)⟩, ⟨578, true, (236447/1000000)⟩, ⟨179, true, (63999/500000)⟩, ⟨134, false, (875393/1000000)⟩, ⟨123, true, (114717/1000000)⟩, ⟨357, true, (34301/200000)⟩, ⟨78, true, (75399/250000)⟩, ⟨18, true, (173103/500000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26263731287/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 26, 27, 28, 30, 34, 39, 40, 41, 43, 46, 47, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [49, 70, 12, 7, 14, 68, 43], ⟨137, true, (71103/500000)⟩⟩, ⟨.polynomial 14, [13, 6, 12, 69, 58, 68, 46], ⟨789, true, (20163/125000)⟩⟩, ⟨.polynomial 15, [11, 34, 60, 65, 15, 64, 42], ⟨136, true, (30653/200000)⟩⟩, ⟨.polynomial 17, [53, 22, 68, 16, 34, 61, 38], ⟨16, true, (40083/250000)⟩⟩, ⟨.polynomial 60, [52, 23, 34, 62, 69, 61, 39], ⟨67, true, (115683/1000000)⟩⟩, ⟨.polynomial 61, [36, 28, 13, 73, 71, 30, 47], ⟨157, true, (107017/1000000)⟩⟩, ⟨.polynomial 19, [30, 55, 65, 16, 21, 56, 42], ⟨467, true, (107741/1000000)⟩⟩, ⟨.polynomial 22, [39, 58, 70, 66, 35, 0, 34], ⟨267, true, (20007/200000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (20007/200000)⟩, ⟨467, true, (107741/1000000)⟩, ⟨157, true, (107017/1000000)⟩, ⟨67, true, (115683/1000000)⟩, ⟨16, true, (40083/250000)⟩, ⟨136, true, (30653/200000)⟩, ⟨789, true, (20163/125000)⟩, ⟨137, true, (71103/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [78, 56, 37, 73, 76, 30, 28], ⟨37, true, (207521/1000000)⟩⟩, ⟨.polynomial 26, [5, 74, 59], ⟨18, true, (86583/250000)⟩⟩, ⟨.polynomial 63, [5, 75, 58], ⟨78, true, (301683/1000000)⟩⟩, ⟨.polynomial 69, [76, 53, 11], ⟨69, false, (79763/125000)⟩⟩, ⟨.polynomial 70, [74, 4, 5], ⟨247, true, (37597/125000)⟩⟩, ⟨.polynomial 73, [10, 35, 63], ⟨138, true, (374263/1000000)⟩⟩, ⟨.polynomial 74, [13, 71, 40], ⟨139, true, (90801/250000)⟩⟩, ⟨.polynomial 29, [69, 8, 66], ⟨146, true, (293741/1000000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (293741/1000000)⟩, ⟨139, true, (90801/250000)⟩, ⟨138, true, (374263/1000000)⟩, ⟨247, true, (37597/125000)⟩, ⟨69, false, (79763/125000)⟩, ⟨78, true, (301683/1000000)⟩, ⟨18, true, (86583/250000)⟩, ⟨37, true, (207521/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 75, [65, 42, 14], ⟨189, true, (191151/500000)⟩⟩, ⟨.polynomial 64, [29, 54], ⟨357, true, (171507/1000000)⟩⟩, ⟨.polynomial 65, [27, 34], ⟨149, true, (137689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [62, 44, 8, 87, 24, 83], ⟨79, true, (24107/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [63, 45, 9, 88, 66, 58, 80], ⟨347, false, (152059/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 46, 10, 89, 65, 58], ⟨378, false, (691/1600)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [65, 47, 11, 90, 65], ⟨578, false, (120453/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 70, 3, 18, 90, 24, 26], ⟨578, true, (118379/500000)⟩⟩]
def state53 : List Endpoint := [⟨578, true, (118379/500000)⟩, ⟨578, false, (120453/250000)⟩, ⟨378, false, (691/1600)⟩, ⟨347, false, (152059/250000)⟩, ⟨79, true, (24107/200000)⟩, ⟨149, true, (137689/1000000)⟩, ⟨357, true, (171507/1000000)⟩, ⟨189, true, (191151/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [41, 72, 89, 19, 88, 22], ⟨689, true, (36351/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [67, 23, 5, 14, 43, 81, 80], ⟨457, true, (134941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 10, 47, 88, 58, 87], ⟨346, true, (112081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 11, 48, 89, 66, 61], ⟨169, false, (121987/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 82, 30, 15, 32, 83, 80], ⟨579, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [8, 22, 88, 2, 57, 92, 31], ⟨126, true, (104547/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [8, 78, 52, 89, 67, 7], ⟨568, false, (187137/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [3, 78, 57, 82, 41, 84, 37], ⟨478, true, (74349/500000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (74349/500000)⟩, ⟨568, false, (187137/500000)⟩, ⟨126, true, (104547/500000)⟩, ⟨579, true, (20953/200000)⟩, ⟨169, false, (121987/250000)⟩, ⟨346, true, (112081/1000000)⟩, ⟨457, true, (134941/1000000)⟩, ⟨689, true, (36351/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨478, true, (74349/500000)⟩, ⟨568, false, (187137/500000)⟩, ⟨126, true, (104547/500000)⟩, ⟨579, true, (20953/200000)⟩, ⟨346, true, (112081/1000000)⟩, ⟨457, true, (134941/1000000)⟩, ⟨689, true, (36351/250000)⟩, ⟨578, true, (118379/500000)⟩, ⟨79, true, (24107/200000)⟩, ⟨149, true, (137689/1000000)⟩, ⟨357, true, (171507/1000000)⟩, ⟨189, true, (191151/500000)⟩, ⟨139, true, (90801/250000)⟩, ⟨138, true, (374263/1000000)⟩, ⟨78, true, (301683/1000000)⟩, ⟨18, true, (86583/250000)⟩, ⟨37, true, (207521/1000000)⟩, ⟨467, true, (107741/1000000)⟩, ⟨157, true, (107017/1000000)⟩, ⟨789, true, (20163/125000)⟩, ⟨59, true, (136257/1000000)⟩, ⟨169, true, (156999/500000)⟩, ⟨378, true, (156999/500000)⟩, ⟨368, true, (63999/500000)⟩, ⟨179, true, (63999/500000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (494974973493/1000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15, 17, 18, 21, 22, 23, 25, 26, 30, 37, 41, 44, 54, 58, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [16, 8, 48], ⟨39, true, (6579/15625)⟩⟩, ⟨.polynomial 39, [60, 59, 6], ⟨45, true, (320941/1000000)⟩⟩, ⟨.polynomial 0, [37, 60, 9], ⟨78, false, (546737/1000000)⟩⟩, ⟨.polynomial 42, [36, 55, 5], ⟨146, false, (574401/1000000)⟩⟩, ⟨.polynomial 43, [8, 54, 21], ⟨347, true, (156411/500000)⟩⟩, ⟨.polynomial 48, [28, 54, 11], ⟨389, true, (183201/500000)⟩⟩, ⟨.polynomial 49, [51, 6, 46], ⟨148, true, (167349/500000)⟩⟩, ⟨.polynomial 50, [25, 14, 47], ⟨158, true, (17471/40000)⟩⟩]
def state55 : List Endpoint := [⟨158, true, (17471/40000)⟩, ⟨148, true, (167349/500000)⟩, ⟨389, true, (183201/500000)⟩, ⟨347, true, (156411/500000)⟩, ⟨146, false, (574401/1000000)⟩, ⟨78, false, (546737/1000000)⟩, ⟨45, true, (320941/1000000)⟩, ⟨39, true, (6579/15625)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 53, [65, 64, 28, 23, 42], ⟨15, true, (31869/250000)⟩⟩, ⟨.polynomial 54, [56, 18, 55, 2, 35], ⟨489, true, (8973/62500)⟩⟩, ⟨.polynomial 55, [8, 53, 1, 56, 36], ⟨59, true, (136283/1000000)⟩⟩, ⟨.polynomial 56, [58, 54, 57, 3, 37], ⟨589, true, (16101/100000)⟩⟩, ⟨.polynomial 58, [69, 51, 67, 19, 9], ⟨568, true, (158321/1000000)⟩⟩, ⟨.polynomial 68, [68, 32, 67, 52, 10], ⟨689, true, (145487/1000000)⟩⟩, ⟨.polynomial 59, [54, 74, 36, 5, 27, 72, 49], ⟨137, true, (5689/40000)⟩⟩, ⟨.polynomial 14, [37, 4, 9, 73, 63, 72, 52], ⟨789, true, (32267/200000)⟩⟩]
def state56 : List Endpoint := [⟨789, true, (32267/200000)⟩, ⟨137, true, (5689/40000)⟩, ⟨689, true, (145487/1000000)⟩, ⟨568, true, (158321/1000000)⟩, ⟨589, true, (16101/100000)⟩, ⟨59, true, (136283/1000000)⟩, ⟨489, true, (8973/62500)⟩, ⟨15, true, (31869/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 15, [37, 41, 65, 69, 28, 68, 48], ⟨136, true, (15327/100000)⟩⟩, ⟨.polynomial 17, [58, 16, 72, 29, 32, 66, 45], ⟨16, true, (1283/8000)⟩⟩, ⟨.polynomial 60, [57, 17, 32, 67, 73, 66, 46], ⟨67, true, (115713/1000000)⟩⟩, ⟨.polynomial 61, [34, 22, 30, 77, 75, 26, 53], ⟨157, true, (107081/1000000)⟩⟩, ⟨.polynomial 19, [24, 60, 70, 13, 15, 61, 49], ⟨467, true, (431/4000)⟩⟩, ⟨.polynomial 62, [81, 60, 31, 76, 79, 44, 22], ⟨37, true, (207549/1000000)⟩⟩, ⟨.polynomial 26, [4, 77, 63], ⟨18, true, (2771/8000)⟩⟩, ⟨.polynomial 63, [4, 78, 62], ⟨78, true, (301713/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (301713/1000000)⟩, ⟨18, true, (2771/8000)⟩, ⟨37, true, (207549/1000000)⟩, ⟨467, true, (431/4000)⟩, ⟨157, true, (107081/1000000)⟩, ⟨67, true, (115713/1000000)⟩, ⟨16, true, (1283/8000)⟩, ⟨136, true, (15327/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [79, 58, 10], ⟨69, false, (79751/125000)⟩⟩, ⟨.polynomial 73, [8, 48, 66], ⟨138, true, (93567/250000)⟩⟩, ⟨.polynomial 74, [11, 74, 50], ⟨139, true, (363223/1000000)⟩⟩, ⟨.polynomial 29, [72, 6, 69], ⟨146, true, (47/160)⟩⟩, ⟨.polynomial 65, [49, 24], ⟨149, true, (34423/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [64, 36, 5, 87, 18, 83], ⟨79, true, (30137/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [65, 37, 6, 88, 66, 60], ⟨378, false, (215937/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [66, 38, 7, 89, 66], ⟨578, false, (240891/500000)⟩⟩]
def state58 : List Endpoint := [⟨578, false, (240891/500000)⟩, ⟨378, false, (215937/500000)⟩, ⟨79, true, (30137/250000)⟩, ⟨149, true, (34423/250000)⟩, ⟨146, true, (47/160)⟩, ⟨139, true, (363223/1000000)⟩, ⟨138, true, (93567/250000)⟩, ⟨69, false, (79751/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨578, false, (240891/500000)⟩, ⟨378, false, (215937/500000)⟩, ⟨79, true, (30137/250000)⟩, ⟨149, true, (34423/250000)⟩, ⟨146, true, (47/160)⟩, ⟨139, true, (363223/1000000)⟩, ⟨138, true, (93567/250000)⟩, ⟨69, false, (79751/125000)⟩, ⟨78, true, (301713/1000000)⟩, ⟨18, true, (2771/8000)⟩, ⟨37, true, (207549/1000000)⟩, ⟨467, true, (431/4000)⟩, ⟨157, true, (107081/1000000)⟩, ⟨67, true, (115713/1000000)⟩, ⟨789, true, (32267/200000)⟩, ⟨568, true, (158321/1000000)⟩, ⟨589, true, (16101/100000)⟩, ⟨59, true, (136283/1000000)⟩, ⟨489, true, (8973/62500)⟩, ⟨148, true, (167349/500000)⟩, ⟨78, false, (546737/1000000)⟩, ⟨45, true, (320941/1000000)⟩, ⟨126, true, (104547/500000)⟩, ⟨357, true, (171507/1000000)⟩, ⟨378, true, (156999/500000)⟩, ⟨368, true, (63999/500000)⟩, ⟨179, true, (63999/500000)⟩, ⟨234, true, (114717/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (464233/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨358, false, (464233/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 21, 22, 25, 29, 30, 34, 42, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 38, 2, 13, 56, 15, 16], ⟨578, true, (59223/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [21, 40, 55, 14, 54, 15], ⟨689, true, (36373/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [37, 16, 4, 10, 23, 49, 48], ⟨457, true, (33739/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [37, 7, 25, 55, 30, 54], ⟨346, true, (112083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [38, 8, 26, 56, 37, 33], ⟨169, false, (487947/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [6, 44, 30, 55, 37, 5], ⟨568, false, (23391/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [1, 44, 32, 48, 25, 50, 24], ⟨478, true, (4647/31250)⟩⟩, ⟨.polynomial 38, [17, 9, 55], ⟨39, true, (421097/1000000)⟩⟩]
def state59 : List Endpoint := [⟨39, true, (421097/1000000)⟩, ⟨478, true, (4647/31250)⟩, ⟨568, false, (23391/62500)⟩, ⟨169, false, (487947/1000000)⟩, ⟨346, true, (112083/1000000)⟩, ⟨457, true, (33739/250000)⟩, ⟨689, true, (36373/250000)⟩, ⟨578, true, (59223/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 39, [66, 65, 5], ⟨45, true, (80239/250000)⟩⟩, ⟨.polynomial 0, [45, 66, 8], ⟨78, false, (546603/1000000)⟩⟩, ⟨.polynomial 43, [6, 60, 21], ⟨347, true, (312833/1000000)⟩⟩, ⟨.polynomial 48, [36, 60, 9], ⟨389, true, (36649/100000)⟩⟩, ⟨.polynomial 49, [57, 5, 52], ⟨148, true, (20919/62500)⟩⟩, ⟨.polynomial 50, [25, 12, 53], ⟨158, true, (436973/1000000)⟩⟩, ⟨.polynomial 53, [70, 69, 31, 23, 49], ⟨15, true, (127493/1000000)⟩⟩, ⟨.polynomial 54, [62, 18, 61, 2, 43], ⟨489, true, (143571/1000000)⟩⟩]
def state60 : List Endpoint := [⟨489, true, (143571/1000000)⟩, ⟨15, true, (127493/1000000)⟩, ⟨158, true, (436973/1000000)⟩, ⟨148, true, (20919/62500)⟩, ⟨389, true, (36649/100000)⟩, ⟨347, true, (312833/1000000)⟩, ⟨78, false, (546603/1000000)⟩, ⟨45, true, (80239/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 55, [7, 59, 1, 62, 44], ⟨59, true, (136293/1000000)⟩⟩, ⟨.polynomial 56, [64, 60, 63, 3, 45], ⟨589, true, (16107/100000)⟩⟩, ⟨.polynomial 58, [74, 57, 72, 17, 8], ⟨568, true, (158383/1000000)⟩⟩, ⟨.polynomial 68, [73, 33, 72, 58, 9], ⟨689, true, (18191/125000)⟩⟩, ⟨.polynomial 59, [60, 79, 44, 5, 26, 77, 56], ⟨137, true, (17779/125000)⟩⟩, ⟨.polynomial 14, [45, 4, 9, 78, 69, 77, 58], ⟨789, true, (40337/250000)⟩⟩, ⟨.polynomial 17, [63, 14, 76, 27, 31, 71, 52], ⟨16, true, (16039/100000)⟩⟩, ⟨.polynomial 60, [62, 15, 31, 72, 77, 71, 53], ⟨67, true, (115723/1000000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (115723/1000000)⟩, ⟨16, true, (16039/100000)⟩, ⟨789, true, (40337/250000)⟩, ⟨137, true, (17779/125000)⟩, ⟨689, true, (18191/125000)⟩, ⟨568, true, (158383/1000000)⟩, ⟨589, true, (16107/100000)⟩, ⟨59, true, (136293/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨67, true, (115723/1000000)⟩, ⟨16, true, (16039/100000)⟩, ⟨789, true, (40337/250000)⟩, ⟨137, true, (17779/125000)⟩, ⟨689, true, (18191/125000)⟩, ⟨568, true, (158383/1000000)⟩, ⟨589, true, (16107/100000)⟩, ⟨59, true, (136293/1000000)⟩, ⟨489, true, (143571/1000000)⟩, ⟨148, true, (20919/62500)⟩, ⟨347, true, (312833/1000000)⟩, ⟨45, true, (80239/250000)⟩, ⟨568, false, (23391/62500)⟩, ⟨169, false, (487947/1000000)⟩, ⟨346, true, (112083/1000000)⟩, ⟨578, true, (59223/250000)⟩, ⟨357, true, (171507/1000000)⟩, ⟨368, true, (63999/500000)⟩, ⟨179, true, (63999/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 18, 19, 20, 23, 47, 49, 50, 52, 54, 55, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 19, [14, 26, 36, 9, 10, 27, 21], ⟨467, true, (13469/125000)⟩⟩, ⟨.polynomial 62, [45, 26, 17, 40, 43, 18, 13], ⟨37, true, (207559/1000000)⟩⟩, ⟨.polynomial 26, [3, 41, 29], ⟨18, true, (34639/100000)⟩⟩, ⟨.polynomial 63, [3, 42, 28], ⟨78, true, (301723/1000000)⟩⟩, ⟨.polynomial 69, [43, 26, 8], ⟨69, false, (637967/1000000)⟩⟩, ⟨.polynomial 27, [19, 41, 4], ⟨347, true, (62567/200000)⟩⟩, ⟨.polynomial 74, [9, 40, 24], ⟨139, true, (36323/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [30, 22, 3, 49, 14, 45], ⟨79, true, (120553/1000000)⟩⟩]
def state62 : List Endpoint := [⟨79, true, (120553/1000000)⟩, ⟨139, true, (36323/100000)⟩, ⟨347, true, (62567/200000)⟩, ⟨69, false, (637967/1000000)⟩, ⟨78, true, (301723/1000000)⟩, ⟨18, true, (34639/100000)⟩, ⟨37, true, (207559/1000000)⟩, ⟨467, true, (13469/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 32, 0, 8, 49, 13, 14], ⟨578, true, (4739/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [31, 11, 1, 5, 20, 42, 41], ⟨457, true, (67481/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [23, 34, 28, 38, 19, 40, 18], ⟨478, true, (29741/200000)⟩⟩, ⟨.polynomial 38, [9, 3, 45], ⟨39, true, (52639/125000)⟩⟩, ⟨.polynomial 39, [55, 54, 2], ⟨45, true, (160481/500000)⟩⟩, ⟨.polynomial 49, [44, 2, 39], ⟨148, true, (66941/200000)⟩⟩, ⟨.polynomial 53, [55, 54, 21, 11, 36], ⟨15, true, (127499/1000000)⟩⟩, ⟨.polynomial 55, [2, 44, 0, 47, 34], ⟨59, true, (17037/125000)⟩⟩]
def state63 : List Endpoint := [⟨59, true, (17037/125000)⟩, ⟨15, true, (127499/1000000)⟩, ⟨148, true, (66941/200000)⟩, ⟨45, true, (160481/500000)⟩, ⟨39, true, (52639/125000)⟩, ⟨478, true, (29741/200000)⟩, ⟨457, true, (67481/500000)⟩, ⟨578, true, (4739/20000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨59, true, (17037/125000)⟩, ⟨148, true, (66941/200000)⟩, ⟨39, true, (52639/125000)⟩, ⟨578, true, (4739/20000)⟩, ⟨139, true, (36323/100000)⟩, ⟨347, true, (62567/200000)⟩, ⟨78, true, (301723/1000000)⟩, ⟨18, true, (34639/100000)⟩, ⟨346, true, (112083/1000000)⟩, ⟨389, false, (164560161149461/251000000000000)⟩, ⟨138, false, (164560161149461/251000000000000)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 2, 4, 7, 9, 10, 12, 13, 30, 36, 37, 39, 41, 42, 43, 44, 47, 50, 51, 52, 53, 54, 55, 57, 58] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 17, [14, 2, 22, 4, 7, 18, 9], ⟨16, true, (32079/200000)⟩⟩, ⟨.polynomial 60, [13, 3, 7, 19, 23, 18, 10], ⟨67, true, (57863/500000)⟩⟩, ⟨.polynomial 19, [10, 15, 21, 3, 7, 16, 12], ⟨467, true, (107753/1000000)⟩⟩, ⟨.polynomial 26, [2, 25, 17], ⟨18, true, (69279/200000)⟩⟩, ⟨.polynomial 63, [2, 26, 16], ⟨78, true, (150863/500000)⟩⟩, ⟨.polynomial 29, [21, 2, 20], ⟨146, true, (293753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [17, 9, 1, 30, 6, 27], ⟨79, true, (24111/200000)⟩⟩]
def state64 : List Endpoint := [⟨79, true, (24111/200000)⟩, ⟨146, true, (293753/1000000)⟩, ⟨78, true, (150863/500000)⟩, ⟨18, true, (69279/200000)⟩, ⟨467, true, (107753/1000000)⟩, ⟨67, true, (57863/500000)⟩, ⟨16, true, (32079/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-69279/200000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-112083/1000000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-293753/1000000),[])]
def factor5 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-150863/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-24111/200000),[])]
def factor7 : Polynomial := [(1,[5]),(-1,[3])]
def factor8 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation9
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation9
def factor9 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation10
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation10
def factor10 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (69279/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((69279/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (112083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((112083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (293753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((293753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (150863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((150863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (24111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((24111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation9.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation9.rel.index facts true).getD [] = (CoordinateRelation9.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.rel.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation10.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation10.rel.index facts true).getD [] = (CoordinateRelation10.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.rel.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(5301/10000)), ((31/251),(31657/55000)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((103447/250000),(83137/100000)), ((43301/200000),(291371/500000)), ((1281/10000),(36263/62500)), ((425231/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(23201/50000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(5301/10000)), ((31/251),(31657/55000)), ((535767/1000000),(220/251)), ((8373/15625),(220/251)), ((535767/1000000),(220/251)), ((8373/15625),(220/251)), ((413491/1000000),(415801/500000)), ((43301/200000),(291371/500000)), ((1281/10000),(58057/100000)), ((425231/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(7252/15625)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(7252/15625)⟩, ⟨1,0,false,(5301/10000)⟩, ⟨2,3,true,(8373/15625)⟩, ⟨3,6,false,(415801/500000)⟩, ⟨4,7,false,(291371/500000)⟩, ⟨5,9,true,(425231/1000000)⟩, ⟨6,8,true,(1281/10000)⟩, ⟨7,5,true,(8373/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(5301/10000)), ((31/251),(31657/55000)), ((8373/15625),(220/251)), ((267969/500000),(220/251)), ((8373/15625),(220/251)), ((267969/500000),(220/251)), ((413707/1000000),(831399/1000000)), ((43301/200000),(291371/500000)), ((1281/10000),(580289/1000000)), ((425231/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232031/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,4,true,(8373/15625)⟩, ⟨9,6,true,(413707/1000000)⟩, ⟨10,8,false,(580289/1000000)⟩, ⟨11,2,true,(8373/15625)⟩, ⟨0,11,false,(232031/500000)⟩, ⟨2,3,true,(267969/500000)⟩, ⟨3,6,false,(831399/1000000)⟩, ⟨7,5,true,(267969/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(5301/10000)), ((31/251),(31657/55000)), ((267969/500000),(220/251)), ((26799/50000),(220/251)), ((267969/500000),(220/251)), ((26799/50000),(220/251)), ((413757/1000000),(83137/100000)), ((43301/200000),(291371/500000)), ((1281/10000),(7253/12500)), ((425231/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(23201/50000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨8,4,true,(267969/500000)⟩, ⟨9,6,true,(413757/1000000)⟩, ⟨10,8,false,(7253/12500)⟩, ⟨11,2,true,(267969/500000)⟩, ⟨0,11,false,(23201/50000)⟩, ⟨2,3,true,(26799/50000)⟩, ⟨3,6,false,(83137/100000)⟩, ⟨7,5,true,(26799/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨8,4,true,(26799/50000)⟩, ⟨9,6,true,(103447/250000)⟩, ⟨10,8,false,(36263/62500)⟩, ⟨11,2,true,(26799/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmpm
