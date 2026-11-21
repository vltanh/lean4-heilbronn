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

/-! The scalar contradiction of the CR/SH route Rppmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmpmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,7,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,0) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (5,7,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (200090061651/627500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (216226336651/627500000000)⟩, ⟨249, true, (201789981/630010000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23201/50000))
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
    cap_seed hs (3,4,9) true (2600526981/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2600526981/3150050000))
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
    cap_seed hs (3,4,5) true (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23201/50000))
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
    cap_seed hs (2,5,8) false (2600526981/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2600526981/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,4) true (525247081/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((525247081/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6550331/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6550331/12550000))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (200090061651/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-200090061651/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26799/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (216226336651/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-216226336651/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (201789981/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-201789981/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26799/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (1,[479, 25]), (-1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 6 4 5 1 9
def clause : Clause := [[(1,[145, 269]), (-1,[159, 246]), (-1,[149, 256]), (-1,[459, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 8 2 3 6 9
def clause : Clause := [[(-1,[236, 789]), (-1,[369, 278]), (1,[269, 378]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 8 3 4 6 9
def clause : Clause := [[(-1,[346, 789]), (1,[469, 378]), (-1,[369, 478]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.supportPent (4,5,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C125

namespace C126
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(1,[267]), (-1,[279]), (-1,[269]), (1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C132

namespace C133
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (-1,[267, 15]), (1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(-1,[267, 59]), (1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(1,[136, 78]), (-1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,2,3,9⟩
def clause : Clause := [[(-1,[26, 369]), (1,[36, 269]), (-1,[69, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 6 8 0 2 7 9
def clause : Clause := [[(1,[27, 689]), (-1,[279, 68]), (-1,[79, 268]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (-1,[38, 279]), (1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (-1,[379]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨2,0,3,6,9⟩
def clause : Clause := [[(-1,[23, 269]), (1,[26, 239]), (-1,[29, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(-1,[26, 167]), (-1,[16, 267]), (1,[67, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(-1,[247, 579]), (1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨9,0,2,6,7⟩
def clause : Clause := [[(1,[29, 679]), (-1,[69, 279]), (-1,[79, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 5 1 6 7 9
def clause : Clause := [[(-1,[167, 59]), (-1,[679, 15]), (1,[179, 56]), (-1,[169, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 9 5 6 7 8
def clause : Clause := [[(1,[567, 289]), (-1,[678, 259]), (-1,[578, 269]), (-1,[568, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 4 7 2 3 6 9
def clause : Clause := [[(-1,[236, 479]), (-1,[369, 247]), (1,[269, 347]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 1 7 0 2 6 9
def clause : Clause := [[(-1,[26, 179]), (-1,[269, 17]), (1,[69, 127]), (-1,[29, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 1 7 2 3 6 9
def clause : Clause := [[(-1,[236, 179]), (-1,[369, 127]), (1,[269, 137]), (-1,[239, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    signed_clause hs C132.terms (by
      have h := p.upper_area.2
      norm_num [C132.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 61, 32], ⟨127, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [97, 78, 94, 92, 22], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [94, 80, 93, 87, 21], ⟨37, true, (180477/1000000)⟩⟩, ⟨.polynomial 3, [88, 80, 86, 81, 22], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [100, 75, 98, 80, 32], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [76, 71, 75, 72, 21], ⟨126, true, (147369/1000000)⟩⟩, ⟨.polynomial 6, [102, 61, 98, 79, 28], ⟨235, true, (118247/1000000)⟩⟩, ⟨.polynomial 7, [103, 56, 97, 80, 29], ⟨239, true, (104903/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (104903/1000000)⟩, ⟨235, true, (118247/1000000)⟩, ⟨126, true, (147369/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180477/1000000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨127, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 65, 81, 66, 13], ⟨234, true, (56763/500000)⟩⟩, ⟨.polynomial 9, [0, 54, 79, 67, 24], ⟨346, true, (109773/1000000)⟩⟩, ⟨.polynomial 10, [94, 56, 93, 57, 30], ⟨589, true, (111671/1000000)⟩⟩, ⟨.polynomial 11, [83, 50, 78, 57, 14], ⟨259, true, (6249/50000)⟩⟩, ⟨.polynomial 12, [71, 51, 68, 58, 15], ⟨359, true, (5287/40000)⟩⟩, ⟨.polynomial 13, [84, 52, 77, 61, 26], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 14, [85, 47, 79, 58, 16], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 15, [73, 48, 69, 59, 17], ⟨137, true, (120173/1000000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (5287/40000)⟩, ⟨259, true, (6249/50000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨346, true, (109773/1000000)⟩, ⟨234, true, (56763/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [102, 5, 93, 63, 35], ⟨489, true, (54591/500000)⟩⟩, ⟨.polynomial 17, [101, 52, 96, 57, 35], ⟨568, true, (125097/1000000)⟩⟩, ⟨.polynomial 18, [97, 49, 95, 53, 36], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 19, [99, 8, 96, 58, 19], ⟨59, true, (10859/100000)⟩⟩, ⟨.polynomial 20, [94, 0, 81, 112, 12, 105, 47], ⟨379, true, (20203/200000)⟩⟩, ⟨.polynomial 21, [90, 1, 82, 110, 89, 106, 48], ⟨479, true, (62341/500000)⟩⟩, ⟨.polynomial 22, [84, 2, 82, 107, 83, 106, 49], ⟨789, true, (175051/1000000)⟩⟩, ⟨.polynomial 23, [89, 100, 61, 21, 11, 102, 42], ⟨269, true, (3073/31250)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (3073/31250)⟩, ⟨789, true, (175051/1000000)⟩, ⟨479, true, (62341/500000)⟩, ⟨379, true, (20203/200000)⟩, ⟨59, true, (10859/100000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (125097/1000000)⟩, ⟨489, true, (54591/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 22, 85, 108, 12, 102, 41], ⟨257, true, (62429/500000)⟩⟩, ⟨.polynomial 25, [59, 16, 76, 96, 78, 95, 39], ⟨136, true, (8711/62500)⟩⟩, ⟨.polynomial 26, [115, 87, 111, 94, 113, 14, 51], ⟨457, true, (4681/40000)⟩⟩, ⟨.polynomial 27, [112, 87, 105, 15, 111, 88, 52], ⟨578, true, (108897/500000)⟩⟩, ⟨.polynomial 28, [73, 89, 64, 96, 72, 4, 39], ⟨467, true, (1409/12500)⟩⟩, ⟨.polynomial 29, [73, 89, 62, 97, 72, 90, 40], ⟨478, true, (141911/1000000)⟩⟩, ⟨.polynomial 30, [65, 120, 109, 83, 111, 81, 34], ⟨16, true, (23753/200000)⟩⟩, ⟨.polynomial 31, [61, 121, 109, 82, 110, 10, 35], ⟨67, true, (9351/100000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (9351/100000)⟩, ⟨16, true, (23753/200000)⟩, ⟨478, true, (141911/1000000)⟩, ⟨467, true, (1409/12500)⟩, ⟨578, true, (108897/500000)⟩, ⟨457, true, (4681/40000)⟩, ⟨136, true, (8711/62500)⟩, ⟨257, true, (62429/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [107, 18, 83, 103, 24, 77, 40], ⟨269, true, (119543/1000000)⟩⟩, ⟨.polynomial 33, [105, 69, 99, 77, 103, 74, 32], ⟨456, true, (111003/1000000)⟩⟩, ⟨.polynomial 34, [104, 66, 1, 78, 102, 70, 33], ⟨469, true, (63599/500000)⟩⟩, ⟨.polynomial 35, [96, 116, 31, 100, 128, 68, 35], ⟨27, true, (116953/1000000)⟩⟩, ⟨.polynomial 36, [120, 65, 25, 4, 16, 66, 53], ⟨567, true, (6067/62500)⟩⟩, ⟨.polynomial 37, [28, 73, 108, 89, 32, 8, 45], ⟨267, true, (99323/1000000)⟩⟩, ⟨.polynomial 38, [134, 75, 31, 34, 130, 99, 65], ⟨379, true, (102467/1000000)⟩⟩, ⟨.polynomial 39, [3, 35, 100], ⟨29, true, (39149/125000)⟩⟩]
def state4 : List Endpoint := [⟨29, true, (39149/125000)⟩, ⟨379, true, (102467/1000000)⟩, ⟨267, true, (99323/1000000)⟩, ⟨567, true, (6067/62500)⟩, ⟨27, true, (116953/1000000)⟩, ⟨469, true, (63599/500000)⟩, ⟨456, true, (111003/1000000)⟩, ⟨269, true, (119543/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨29, true, (39149/125000)⟩, ⟨379, true, (102467/1000000)⟩, ⟨267, true, (99323/1000000)⟩, ⟨567, true, (6067/62500)⟩, ⟨27, true, (116953/1000000)⟩, ⟨469, true, (63599/500000)⟩, ⟨456, true, (111003/1000000)⟩, ⟨67, true, (9351/100000)⟩, ⟨16, true, (23753/200000)⟩, ⟨478, true, (141911/1000000)⟩, ⟨467, true, (1409/12500)⟩, ⟨578, true, (108897/500000)⟩, ⟨457, true, (4681/40000)⟩, ⟨136, true, (8711/62500)⟩, ⟨257, true, (62429/500000)⟩, ⟨789, true, (175051/1000000)⟩, ⟨479, true, (62341/500000)⟩, ⟨59, true, (10859/100000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨568, true, (125097/1000000)⟩, ⟨489, true, (54591/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (5287/40000)⟩, ⟨259, true, (6249/50000)⟩, ⟨589, true, (111671/1000000)⟩, ⟨346, true, (109773/1000000)⟩, ⟨234, true, (56763/500000)⟩, ⟨235, true, (118247/1000000)⟩, ⟨126, true, (147369/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180477/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 79, 81, 82, 84, 86, 87, 88, 90, 91, 92, 96, 97, 98, 99, 101, 103, 106, 110, 111, 113, 117, 119, 120, 122, 124, 125, 127, 128, 132, 134, 135, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [53, 32, 89], ⟨357, false, (301509/500000)⟩⟩, ⟨.polynomial 41, [91, 90, 13], ⟨45, true, (12121/40000)⟩⟩, ⟨.polynomial 42, [92, 33, 18], ⟨49, true, (320921/1000000)⟩⟩, ⟨.polynomial 43, [92, 10, 6], ⟨56, true, (141791/500000)⟩⟩, ⟨.polynomial 44, [93, 53, 15], ⟨78, false, (565701/1000000)⟩⟩, ⟨.polynomial 45, [13, 90, 67], ⟨18, true, (60953/200000)⟩⟩, ⟨.polynomial 46, [13, 91, 65], ⟨78, true, (27951/100000)⟩⟩, ⟨.polynomial 47, [92, 55, 25], ⟨69, false, (331661/500000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (331661/500000)⟩, ⟨78, true, (27951/100000)⟩, ⟨18, true, (60953/200000)⟩, ⟨78, false, (565701/1000000)⟩, ⟨56, true, (141791/500000)⟩, ⟨49, true, (320921/1000000)⟩, ⟨45, true, (12121/40000)⟩, ⟨357, false, (301509/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [89, 88, 14], ⟨245, true, (297003/1000000)⟩⟩, ⟨.polynomial 49, [90, 11, 19], ⟨247, true, (305043/1000000)⟩⟩, ⟨.polynomial 50, [90, 89, 29], ⟨258, true, (311097/1000000)⟩⟩, ⟨.polynomial 51, [13, 90, 70], ⟨278, true, (285323/1000000)⟩⟩, ⟨.polynomial 52, [39, 85, 22], ⟨347, true, (315493/1000000)⟩⟩, ⟨.polynomial 53, [40, 85, 18], ⟨349, true, (329971/1000000)⟩⟩, ⟨.polynomial 54, [81, 24, 77], ⟨146, true, (1867/6250)⟩⟩, ⟨.polynomial 55, [82, 24, 75], ⟨148, true, (327911/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (327911/1000000)⟩, ⟨146, true, (1867/6250)⟩, ⟨349, true, (329971/1000000)⟩, ⟨347, true, (315493/1000000)⟩, ⟨278, true, (285323/1000000)⟩, ⟨258, true, (311097/1000000)⟩, ⟨247, true, (305043/1000000)⟩, ⟨245, true, (297003/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [81, 19, 79], ⟨156, true, (4423/15625)⟩⟩, ⟨.polynomial 57, [11, 53], ⟨13, true, (109507/1000000)⟩⟩, ⟨.polynomial 58, [18, 10], ⟨26, true, (22023/200000)⟩⟩, ⟨.polynomial 59, [90, 14], ⟨38, true, (124717/1000000)⟩⟩, ⟨.polynomial 60, [91, 19], ⟨358, true, (5727/50000)⟩⟩, ⟨.polynomial 61, [49], ⟨123, true, (56763/500000)⟩⟩, ⟨.polynomial 62, [98], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [81, 104, 114, 4, 80, 73], ⟨56, false, (591481/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, false, (591481/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (56763/500000)⟩, ⟨358, true, (5727/50000)⟩, ⟨38, true, (124717/1000000)⟩, ⟨26, true, (22023/200000)⟩, ⟨13, true, (109507/1000000)⟩, ⟨156, true, (4423/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [82, 105, 115, 5, 41, 49, 92], ⟨569, true, (99411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [80, 103, 56, 29, 23, 16, 93], ⟨457, true, (6541/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [81, 104, 57, 30, 22, 106, 1], ⟨567, true, (15637/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [82, 105, 58, 31, 115, 16, 53], ⟨578, true, (241531/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [78, 2, 117, 118, 86, 75], ⟨247, false, (293593/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [5, 2, 36, 118, 115, 93, 90], ⟨179, true, (24449/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 49, 115, 26, 125, 59, 113], ⟨236, true, (47839/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [80, 3, 24, 120, 123, 11], ⟨37, true, (92077/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (92077/500000)⟩, ⟨236, true, (47839/500000)⟩, ⟨179, true, (24449/200000)⟩, ⟨247, false, (293593/500000)⟩, ⟨578, true, (241531/1000000)⟩, ⟨567, true, (15637/125000)⟩, ⟨457, true, (6541/40000)⟩, ⟨569, true, (99411/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 4, 25, 121, 81], ⟨78, false, (135491/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [82, 5, 26, 122, 50, 117], ⟨79, true, (21653/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 6, 27, 123, 129, 63, 117], ⟨237, true, (101051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [84, 7, 28, 124, 92, 24], ⟨257, false, (181871/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [85, 8, 29, 125, 90, 76, 111], ⟨347, false, (617491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [86, 9, 30, 126, 90, 16], ⟨357, false, (491831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [87, 10, 31, 127, 90, 75], ⟨378, false, (432417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [88, 11, 32, 128, 88], ⟨578, false, (100797/200000)⟩⟩]
def state9 : List Endpoint := [⟨578, false, (100797/200000)⟩, ⟨378, false, (432417/1000000)⟩, ⟨357, false, (491831/1000000)⟩, ⟨347, false, (617491/1000000)⟩, ⟨257, false, (181871/500000)⟩, ⟨237, true, (101051/1000000)⟩, ⟨79, true, (21653/200000)⟩, ⟨78, false, (135491/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 99, 125, 47, 38, 14, 109], ⟨456, true, (141141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [8, 100, 126, 48, 38, 57, 61], ⟨469, true, (5927/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 101, 127, 49, 130, 14], ⟨568, true, (32107/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 102, 128, 50, 127, 58], ⟨689, true, (149127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [91, 3, 124, 125, 90, 114], ⟨146, false, (61023/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [92, 4, 125, 126, 89, 22], ⟨156, false, (644557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [92, 31, 76, 127, 74, 122], ⟨346, true, (112327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [93, 32, 77, 128, 72, 115, 111], ⟨569, true, (103899/1000000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (103899/1000000)⟩, ⟨346, true, (112327/1000000)⟩, ⟨156, false, (644557/1000000)⟩, ⟨146, false, (61023/100000)⟩, ⟨689, true, (149127/1000000)⟩, ⟨568, true, (32107/200000)⟩, ⟨469, true, (5927/40000)⟩, ⟨456, true, (141141/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨569, true, (103899/1000000)⟩, ⟨346, true, (112327/1000000)⟩, ⟨156, false, (644557/1000000)⟩, ⟨146, false, (61023/100000)⟩, ⟨689, true, (149127/1000000)⟩, ⟨568, true, (32107/200000)⟩, ⟨469, true, (5927/40000)⟩, ⟨456, true, (141141/1000000)⟩, ⟨578, false, (100797/200000)⟩, ⟨378, false, (432417/1000000)⟩, ⟨357, false, (491831/1000000)⟩, ⟨347, false, (617491/1000000)⟩, ⟨257, false, (181871/500000)⟩, ⟨237, true, (101051/1000000)⟩, ⟨79, true, (21653/200000)⟩, ⟨37, true, (92077/500000)⟩, ⟨236, true, (47839/500000)⟩, ⟨179, true, (24449/200000)⟩, ⟨247, false, (293593/500000)⟩, ⟨578, true, (241531/1000000)⟩, ⟨457, true, (6541/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (56763/500000)⟩, ⟨38, true, (124717/1000000)⟩, ⟨13, true, (109507/1000000)⟩, ⟨156, true, (4423/15625)⟩, ⟨148, true, (327911/1000000)⟩, ⟨146, true, (1867/6250)⟩, ⟨349, true, (329971/1000000)⟩, ⟨347, true, (315493/1000000)⟩, ⟨278, true, (285323/1000000)⟩, ⟨247, true, (305043/1000000)⟩, ⟨78, true, (27951/100000)⟩, ⟨18, true, (60953/200000)⟩, ⟨29, true, (39149/125000)⟩, ⟨379, true, (102467/1000000)⟩, ⟨267, true, (99323/1000000)⟩, ⟨467, true, (1409/12500)⟩, ⟨136, true, (8711/62500)⟩, ⟨257, true, (62429/500000)⟩, ⟨789, true, (175051/1000000)⟩, ⟨479, true, (62341/500000)⟩, ⟨59, true, (10859/100000)⟩, ⟨489, true, (54591/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (5287/40000)⟩, ⟨259, true, (6249/50000)⟩, ⟨235, true, (118247/1000000)⟩, ⟨126, true, (147369/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 38, 41, 42, 48, 49, 50, 58, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [64, 27, 50, 95, 60, 52], ⟨169, false, (495753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 83, 46, 32, 49, 84, 80], ⟨579, true, (96393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 39, 38, 97, 99, 91, 88], ⟨368, true, (122459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [64, 8, 96, 97, 95, 1, 43], ⟨679, true, (821/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [64, 21, 96, 49, 53, 92, 51], ⟨357, true, (3773/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [65, 22, 97, 50, 21, 43, 92], ⟨367, true, (101061/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [66, 23, 98, 51, 100, 31, 6], ⟨567, true, (62993/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [64, 89, 51, 36, 65, 28], ⟨457, false, (343521/1000000)⟩⟩]
def state11 : List Endpoint := [⟨457, false, (343521/1000000)⟩, ⟨567, true, (62993/500000)⟩, ⟨367, true, (101061/1000000)⟩, ⟨357, true, (3773/20000)⟩, ⟨679, true, (821/8000)⟩, ⟨368, true, (122459/1000000)⟩, ⟨579, true, (96393/1000000)⟩, ⟨169, false, (495753/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 90, 52, 37, 55, 91, 87], ⟨579, true, (24289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [20, 46, 3, 10, 31, 105, 54], ⟨126, true, (209737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [21, 47, 4, 11, 68, 2], ⟨456, false, (366157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [67, 17, 98, 12, 120, 119, 45], ⟨26, true, (143913/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [21, 87, 9, 6, 118, 115, 114], ⟨56, true, (82183/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [22, 88, 10, 7, 37, 114, 46], ⟨16, true, (73021/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [23, 89, 11, 8, 29, 46], ⟨67, true, (10493/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [24, 90, 12, 9, 43, 56, 58], ⟨469, true, (5033/31250)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (5033/31250)⟩, ⟨67, true, (10493/100000)⟩, ⟨16, true, (73021/500000)⟩, ⟨56, true, (82183/250000)⟩, ⟨26, true, (143913/1000000)⟩, ⟨456, false, (366157/1000000)⟩, ⟨126, true, (209737/1000000)⟩, ⟨579, true, (24289/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [25, 91, 13, 10, 71, 24], ⟨568, false, (377603/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [70, 21, 104, 14, 30, 47, 109], ⟨267, true, (122121/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [21, 96, 55, 100, 114, 8], ⟨127, true, (13773/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [22, 97, 56, 101, 40, 8], ⟨457, false, (299243/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [22, 98, 13, 100, 69, 42, 36], ⟨237, true, (51211/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [20, 17, 38, 99, 128, 9, 55], ⟨27, true, (7343/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [21, 18, 39, 100, 48, 103, 65], ⟨478, true, (18083/125000)⟩⟩, ⟨.polynomial 63, [121, 94], ⟨289, true, (24029/62500)⟩⟩]
def state13 : List Endpoint := [⟨289, true, (24029/62500)⟩, ⟨478, true, (18083/125000)⟩, ⟨27, true, (7343/50000)⟩, ⟨237, true, (51211/500000)⟩, ⟨457, false, (299243/1000000)⟩, ⟨127, true, (13773/100000)⟩, ⟨267, true, (122121/1000000)⟩, ⟨568, false, (377603/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨289, true, (24029/62500)⟩, ⟨478, true, (18083/125000)⟩, ⟨27, true, (7343/50000)⟩, ⟨237, true, (51211/500000)⟩, ⟨457, false, (299243/1000000)⟩, ⟨127, true, (13773/100000)⟩, ⟨267, true, (122121/1000000)⟩, ⟨568, false, (377603/1000000)⟩, ⟨469, true, (5033/31250)⟩, ⟨67, true, (10493/100000)⟩, ⟨16, true, (73021/500000)⟩, ⟨56, true, (82183/250000)⟩, ⟨26, true, (143913/1000000)⟩, ⟨126, true, (209737/1000000)⟩, ⟨579, true, (24289/250000)⟩, ⟨567, true, (62993/500000)⟩, ⟨367, true, (101061/1000000)⟩, ⟨357, true, (3773/20000)⟩, ⟨679, true, (821/8000)⟩, ⟨368, true, (122459/1000000)⟩, ⟨346, true, (112327/1000000)⟩, ⟨689, true, (149127/1000000)⟩, ⟨568, true, (32107/200000)⟩, ⟨456, true, (141141/1000000)⟩, ⟨378, false, (432417/1000000)⟩, ⟨357, false, (491831/1000000)⟩, ⟨257, false, (181871/500000)⟩, ⟨79, true, (21653/200000)⟩, ⟨37, true, (92077/500000)⟩, ⟨236, true, (47839/500000)⟩, ⟨179, true, (24449/200000)⟩, ⟨247, false, (293593/500000)⟩, ⟨578, true, (241531/1000000)⟩, ⟨457, true, (6541/40000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (56763/500000)⟩, ⟨38, true, (124717/1000000)⟩, ⟨146, true, (1867/6250)⟩, ⟨379, true, (102467/1000000)⟩, ⟨467, true, (1409/12500)⟩, ⟨136, true, (8711/62500)⟩, ⟨257, true, (62429/500000)⟩, ⟨59, true, (10859/100000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 25, 28, 29, 31, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 51, 59, 61, 62, 63, 66, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [87, 53], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 65, [13, 97, 87], ⟨24, true, (329913/1000000)⟩⟩, ⟨.polynomial 66, [4, 96, 43], ⟨25, true, (182359/500000)⟩⟩, ⟨.polynomial 67, [5, 30, 86], ⟨29, true, (557/1600)⟩⟩, ⟨.polynomial 68, [32, 31, 42], ⟨39, true, (197443/500000)⟩⟩, ⟨.polynomial 69, [100, 99, 38], ⟨45, true, (13981/40000)⟩⟩, ⟨.polynomial 70, [16, 96, 76], ⟨18, true, (166021/500000)⟩⟩, ⟨.polynomial 71, [16, 97, 75], ⟨78, true, (29093/100000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (29093/100000)⟩, ⟨18, true, (166021/500000)⟩, ⟨45, true, (13981/40000)⟩, ⟨39, true, (197443/500000)⟩, ⟨29, true, (557/1600)⟩, ⟨25, true, (182359/500000)⟩, ⟨24, true, (329913/1000000)⟩, ⟨249, true, (24029/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [94, 93, 31], ⟨245, true, (327141/1000000)⟩⟩, ⟨.polynomial 73, [66, 95, 22], ⟨146, false, (286879/500000)⟩⟩, ⟨.polynomial 74, [96, 16, 49], ⟨247, true, (327841/1000000)⟩⟩, ⟨.polynomial 75, [52, 16, 84], ⟨125, true, (88897/250000)⟩⟩, ⟨.polynomial 76, [97, 96, 34], ⟨258, true, (69307/200000)⟩⟩, ⟨.polynomial 77, [26, 97, 83], ⟨128, true, (395737/1000000)⟩⟩, ⟨.polynomial 0, [19, 97, 44], ⟨129, true, (14119/40000)⟩⟩, ⟨.polynomial 78, [21, 99, 83], ⟨278, true, (308121/1000000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (308121/1000000)⟩, ⟨129, true, (14119/40000)⟩, ⟨128, true, (395737/1000000)⟩, ⟨258, true, (69307/200000)⟩, ⟨125, true, (88897/250000)⟩, ⟨247, true, (327841/1000000)⟩, ⟨146, false, (286879/500000)⟩, ⟨245, true, (327141/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [36, 94, 24], ⟨349, true, (366383/1000000)⟩⟩, ⟨.polynomial 80, [57, 36, 87], ⟨138, true, (70967/200000)⟩⟩, ⟨.polynomial 81, [34, 37, 86], ⟨378, true, (7913/25000)⟩⟩, ⟨.polynomial 82, [38, 97, 40], ⟨389, true, (182293/500000)⟩⟩, ⟨.polynomial 83, [94, 21, 89], ⟨148, true, (41333/125000)⟩⟩, ⟨.polynomial 84, [94, 36, 92], ⟨156, true, (155993/500000)⟩⟩, ⟨.polynomial 85, [95, 54, 91], ⟨158, true, (427531/1000000)⟩⟩, ⟨.polynomial 1, [122, 112, 19, 59, 83], ⟨28, true, (1029/8000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (1029/8000)⟩, ⟨158, true, (427531/1000000)⟩, ⟨156, true, (155993/500000)⟩, ⟨148, true, (41333/125000)⟩, ⟨389, true, (182293/500000)⟩, ⟨378, true, (7913/25000)⟩, ⟨138, true, (70967/200000)⟩, ⟨349, true, (366383/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [117, 115, 66, 17, 82], ⟨15, true, (114773/1000000)⟩⟩, ⟨.polynomial 3, [119, 114, 67, 17, 84], ⟨79, true, (1371/12500)⟩⟩, ⟨.polynomial 87, [125, 13, 23, 114, 91], ⟨235, true, (31683/250000)⟩⟩, ⟨.polynomial 7, [126, 7, 22, 115, 88], ⟨239, true, (7139/50000)⟩⟩, ⟨.polynomial 8, [63, 108, 116, 109, 75], ⟨234, true, (114583/1000000)⟩⟩, ⟨.polynomial 9, [0, 66, 115, 110, 86], ⟨346, true, (112687/1000000)⟩⟩, ⟨.polynomial 88, [106, 73, 105, 9, 64], ⟨489, true, (136343/1000000)⟩⟩, ⟨.polynomial 89, [25, 103, 6, 106, 65], ⟨59, true, (14111/100000)⟩⟩]
def state17 : List Endpoint := [⟨59, true, (14111/100000)⟩, ⟨489, true, (136343/1000000)⟩, ⟨346, true, (112687/1000000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨239, true, (7139/50000)⟩, ⟨235, true, (31683/250000)⟩, ⟨79, true, (1371/12500)⟩, ⟨15, true, (114773/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [23, 104, 20, 107, 66], ⟨259, true, (25937/125000)⟩⟩, ⟨.polynomial 12, [115, 105, 112, 108, 67], ⟨359, true, (12527/62500)⟩⟩, ⟨.polynomial 90, [57, 106, 109, 12, 68], ⟨569, true, (27543/200000)⟩⟩, ⟨.polynomial 91, [111, 107, 110, 12, 69], ⟨589, true, (791/5000)⟩⟩, ⟨.polynomial 13, [123, 108, 21, 113, 91], ⟨149, true, (32209/250000)⟩⟩, ⟨.polynomial 92, [124, 108, 50, 111, 27], ⟨127, true, (73243/500000)⟩⟩, ⟨.polynomial 93, [49, 108, 128, 16, 45], ⟨16, true, (78901/500000)⟩⟩, ⟨.polynomial 20, [42, 7, 122, 136, 11, 133, 105], ⟨379, true, (112431/1000000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (112431/1000000)⟩, ⟨16, true, (78901/500000)⟩, ⟨127, true, (73243/500000)⟩, ⟨149, true, (32209/250000)⟩, ⟨589, true, (791/5000)⟩, ⟨569, true, (27543/200000)⟩, ⟨359, true, (12527/62500)⟩, ⟨259, true, (25937/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨379, true, (112431/1000000)⟩, ⟨16, true, (78901/500000)⟩, ⟨127, true, (73243/500000)⟩, ⟨149, true, (32209/250000)⟩, ⟨589, true, (791/5000)⟩, ⟨569, true, (27543/200000)⟩, ⟨359, true, (12527/62500)⟩, ⟨259, true, (25937/125000)⟩, ⟨59, true, (14111/100000)⟩, ⟨489, true, (136343/1000000)⟩, ⟨346, true, (112687/1000000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨239, true, (7139/50000)⟩, ⟨235, true, (31683/250000)⟩, ⟨79, true, (1371/12500)⟩, ⟨15, true, (114773/1000000)⟩, ⟨28, true, (1029/8000)⟩, ⟨148, true, (41333/125000)⟩, ⟨378, true, (7913/25000)⟩, ⟨138, true, (70967/200000)⟩, ⟨349, true, (366383/1000000)⟩, ⟨278, true, (308121/1000000)⟩, ⟨129, true, (14119/40000)⟩, ⟨128, true, (395737/1000000)⟩, ⟨247, true, (327841/1000000)⟩, ⟨146, false, (286879/500000)⟩, ⟨245, true, (327141/1000000)⟩, ⟨78, true, (29093/100000)⟩, ⟨18, true, (166021/500000)⟩, ⟨45, true, (13981/40000)⟩, ⟨39, true, (197443/500000)⟩, ⟨29, true, (557/1600)⟩, ⟨24, true, (329913/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨289, true, (24029/62500)⟩, ⟨457, false, (299243/1000000)⟩, ⟨267, true, (122121/1000000)⟩, ⟨568, false, (377603/1000000)⟩, ⟨126, true, (209737/1000000)⟩, ⟨579, true, (24289/250000)⟩, ⟨567, true, (62993/500000)⟩, ⟨367, true, (101061/1000000)⟩, ⟨357, true, (3773/20000)⟩, ⟨679, true, (821/8000)⟩, ⟨368, true, (122459/1000000)⟩, ⟨568, true, (32107/200000)⟩, ⟨378, false, (432417/1000000)⟩, ⟨357, false, (491831/1000000)⟩, ⟨257, false, (181871/500000)⟩, ⟨236, true, (47839/500000)⟩, ⟨179, true, (24449/200000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨146, true, (1867/6250)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 44, 46, 47, 53, 54, 55, 56, 57, 58, 59, 62, 64, 65, 66, 69, 70, 71, 74, 77, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 21, [24, 8, 89, 29, 33, 99, 74], ⟨479, true, (82987/500000)⟩⟩, ⟨.polynomial 22, [22, 9, 35, 100, 90, 99, 75], ⟨789, true, (208371/1000000)⟩⟩, ⟨.polynomial 94, [79, 103, 20, 17, 21, 101, 70], ⟨137, true, (67983/500000)⟩⟩, ⟨.polynomial 24, [42, 19, 92, 101, 10, 30, 70], ⟨257, true, (156767/1000000)⟩⟩, ⟨.polynomial 95, [83, 15, 45, 96, 1, 95, 55], ⟨136, true, (159127/1000000)⟩⟩, ⟨.polynomial 96, [22, 54, 24, 96, 92, 43, 65], ⟨268, true, (47999/500000)⟩⟩, ⟨.polynomial 97, [86, 97, 9, 96, 88, 44, 58], ⟨269, true, (32791/250000)⟩⟩, ⟨.polynomial 98, [91, 96, 87, 31, 89, 9, 55], ⟨149, true, (152851/1000000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (152851/1000000)⟩, ⟨269, true, (32791/250000)⟩, ⟨268, true, (47999/500000)⟩, ⟨136, true, (159127/1000000)⟩, ⟨257, true, (156767/1000000)⟩, ⟨137, true, (67983/500000)⟩, ⟨789, true, (208371/1000000)⟩, ⟨479, true, (82987/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [23, 97, 105, 15, 107, 30, 80], ⟨157, true, (54551/500000)⟩⟩, ⟨.polynomial 27, [108, 43, 36, 16, 107, 98, 81], ⟨578, true, (279133/1000000)⟩⟩, ⟨.polynomial 28, [63, 99, 89, 43, 91, 3, 73], ⟨467, true, (65789/500000)⟩⟩, ⟨.polynomial 29, [92, 45, 88, 44, 28, 100, 74], ⟨478, true, (177667/1000000)⟩⟩, ⟨.polynomial 31, [88, 42, 39, 97, 107, 12, 68], ⟨67, true, (56633/500000)⟩⟩, ⟨.polynomial 35, [102, 41, 27, 36, 44, 90, 67], ⟨27, true, (154579/1000000)⟩⟩, ⟨.polynomial 100, [115, 90, 56, 109, 113, 58, 51], ⟨37, true, (208629/1000000)⟩⟩, ⟨.polynomial 101, [64, 13, 100, 36, 27, 91, 61], ⟨269, true, (3577/25000)⟩⟩]
def state20 : List Endpoint := [⟨269, true, (3577/25000)⟩, ⟨37, true, (208629/1000000)⟩, ⟨27, true, (154579/1000000)⟩, ⟨67, true, (56633/500000)⟩, ⟨478, true, (177667/1000000)⟩, ⟨467, true, (65789/500000)⟩, ⟨578, true, (279133/1000000)⟩, ⟨157, true, (54551/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 102, [26, 14, 101, 4, 36, 92, 62], ⟨469, true, (171309/1000000)⟩⟩, ⟨.polynomial 39, [3, 31, 106], ⟨29, true, (357259/1000000)⟩⟩, ⟨.polynomial 42, [118, 32, 17], ⟨49, true, (184327/500000)⟩⟩, ⟨.polynomial 43, [118, 6, 59], ⟨56, true, (83063/250000)⟩⟩, ⟨.polynomial 44, [119, 88, 10], ⟨78, false, (252181/500000)⟩⟩, ⟨.polynomial 45, [22, 116, 99], ⟨18, true, (171901/500000)⟩⟩, ⟨.polynomial 46, [9, 117, 98], ⟨78, true, (149633/500000)⟩⟩, ⟨.polynomial 103, [10, 37, 66], ⟨69, true, (325571/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (325571/1000000)⟩, ⟨78, true, (149633/500000)⟩, ⟨18, true, (171901/500000)⟩, ⟨78, false, (252181/500000)⟩, ⟨56, true, (83063/250000)⟩, ⟨49, true, (184327/500000)⟩, ⟨29, true, (357259/1000000)⟩, ⟨469, true, (171309/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨69, true, (325571/1000000)⟩, ⟨78, true, (149633/500000)⟩, ⟨18, true, (171901/500000)⟩, ⟨78, false, (252181/500000)⟩, ⟨56, true, (83063/250000)⟩, ⟨49, true, (184327/500000)⟩, ⟨29, true, (357259/1000000)⟩, ⟨469, true, (171309/1000000)⟩, ⟨269, true, (3577/25000)⟩, ⟨37, true, (208629/1000000)⟩, ⟨27, true, (154579/1000000)⟩, ⟨67, true, (56633/500000)⟩, ⟨478, true, (177667/1000000)⟩, ⟨467, true, (65789/500000)⟩, ⟨157, true, (54551/500000)⟩, ⟨149, true, (152851/1000000)⟩, ⟨268, true, (47999/500000)⟩, ⟨136, true, (159127/1000000)⟩, ⟨257, true, (156767/1000000)⟩, ⟨789, true, (208371/1000000)⟩, ⟨479, true, (82987/500000)⟩, ⟨379, true, (112431/1000000)⟩, ⟨127, true, (73243/500000)⟩, ⟨589, true, (791/5000)⟩, ⟨569, true, (27543/200000)⟩, ⟨359, true, (12527/62500)⟩, ⟨259, true, (25937/125000)⟩, ⟨59, true, (14111/100000)⟩, ⟨489, true, (136343/1000000)⟩, ⟨346, true, (112687/1000000)⟩, ⟨234, true, (114583/1000000)⟩, ⟨239, true, (7139/50000)⟩, ⟨235, true, (31683/250000)⟩, ⟨79, true, (1371/12500)⟩, ⟨378, true, (7913/25000)⟩, ⟨146, false, (286879/500000)⟩, ⟨245, true, (327141/1000000)⟩, ⟨45, true, (13981/40000)⟩, ⟨24, true, (329913/1000000)⟩, ⟨457, false, (299243/1000000)⟩, ⟨267, true, (122121/1000000)⟩, ⟨126, true, (209737/1000000)⟩, ⟨568, true, (32107/200000)⟩, ⟨357, false, (491831/1000000)⟩, ⟨179, true, (24449/200000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (23201/50000)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 49, 50, 53, 56, 59, 60, 62, 69, 71, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [82, 40, 13], ⟨247, true, (346699/1000000)⟩⟩, ⟨.polynomial 50, [82, 17, 43], ⟨258, true, (349533/1000000)⟩⟩, ⟨.polynomial 104, [24, 82, 46], ⟨129, true, (361731/1000000)⟩⟩, ⟨.polynomial 51, [43, 19, 71], ⟨278, true, (311119/1000000)⟩⟩, ⟨.polynomial 53, [33, 80, 11], ⟨349, true, (94249/250000)⟩⟩, ⟨.polynomial 54, [78, 18, 76], ⟨146, true, (158789/500000)⟩⟩, ⟨.polynomial 55, [79, 18, 75], ⟨148, true, (363667/1000000)⟩⟩, ⟨.polynomial 57, [9, 56], ⟨13, true, (61767/500000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (61767/500000)⟩, ⟨148, true, (363667/1000000)⟩, ⟨146, true, (158789/500000)⟩, ⟨349, true, (94249/250000)⟩, ⟨278, true, (311119/1000000)⟩, ⟨129, true, (361731/1000000)⟩, ⟨258, true, (349533/1000000)⟩, ⟨247, true, (346699/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [42, 11], ⟨38, true, (40117/250000)⟩⟩, ⟨.polynomial 60, [43, 52], ⟨358, true, (32869/200000)⟩⟩, ⟨.polynomial 61, [40], ⟨123, true, (114583/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [77, 29, 101, 21, 98, 8, 83], ⟨179, true, (6461/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [76, 92, 45, 22, 104, 44, 37], ⟨357, true, (212649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [77, 93, 46, 23, 50, 49, 87], ⟨457, true, (22383/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [78, 94, 47, 24, 18, 95, 38], ⟨567, true, (71833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [79, 95, 48, 25, 104, 13, 38], ⟨578, true, (281231/1000000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (281231/1000000)⟩, ⟨567, true, (71833/500000)⟩, ⟨457, true, (22383/125000)⟩, ⟨357, true, (212649/1000000)⟩, ⟨179, true, (6461/50000)⟩, ⟨123, true, (114583/1000000)⟩, ⟨358, true, (32869/200000)⟩, ⟨38, true, (40117/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [76, 0, 17, 106, 76], ⟨78, false, (62783/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [77, 1, 18, 107, 44, 102], ⟨79, true, (15227/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [78, 2, 19, 108, 84, 16], ⟨257, false, (344111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [79, 3, 20, 109, 82, 72, 97], ⟨347, false, (304579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 4, 21, 110, 82, 10], ⟨357, false, (466791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 5, 22, 111, 82, 71], ⟨378, false, (215863/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [82, 6, 23, 112, 82], ⟨578, false, (484229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 91, 109, 34, 60, 9, 98], ⟨456, true, (78217/500000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (78217/500000)⟩, ⟨578, false, (484229/1000000)⟩, ⟨378, false, (215863/500000)⟩, ⟨357, false, (466791/1000000)⟩, ⟨347, false, (304579/500000)⟩, ⟨257, false, (344111/1000000)⟩, ⟨79, true, (15227/125000)⟩, ⟨78, false, (62783/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [7, 92, 110, 35, 29, 44, 52], ⟨469, true, (46211/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [8, 93, 111, 36, 114, 9], ⟨568, true, (7223/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 94, 112, 37, 111, 45], ⟨689, true, (41771/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 0, 27, 113, 121, 111, 58], ⟨236, true, (98281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [87, 47, 10, 29, 122, 112, 59], ⟨237, true, (27499/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [87, 23, 70, 111, 59, 108], ⟨346, true, (115153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [88, 24, 71, 112, 85, 77], ⟨169, false, (97563/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [89, 104, 53, 30, 57, 105, 103], ⟨579, true, (26287/250000)⟩⟩]
def state25 : List Endpoint := [⟨579, true, (26287/250000)⟩, ⟨169, false, (97563/200000)⟩, ⟨346, true, (115153/1000000)⟩, ⟨237, true, (27499/250000)⟩, ⟨236, true, (98281/1000000)⟩, ⟨689, true, (41771/250000)⟩, ⟨568, true, (7223/40000)⟩, ⟨469, true, (46211/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [77, 45, 72, 114, 116, 110, 66], ⟨368, true, (128401/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [89, 7, 49, 114, 113, 1, 52], ⟨679, true, (107409/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [89, 22, 114, 56, 6, 51, 110], ⟨367, true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [15, 48, 0, 5, 24, 118, 57], ⟨126, true, (220363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [16, 49, 1, 6, 89, 75], ⟨456, false, (88247/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [88, 12, 113, 7, 131, 75, 43], ⟨26, true, (156549/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [16, 106, 5, 3, 30, 126, 40], ⟨16, true, (160499/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [17, 107, 6, 4, 48, 40], ⟨67, true, (29409/250000)⟩⟩]
def state26 : List Endpoint := [⟨67, true, (29409/250000)⟩, ⟨16, true, (160499/1000000)⟩, ⟨26, true, (156549/1000000)⟩, ⟨456, false, (88247/250000)⟩, ⟨126, true, (220363/1000000)⟩, ⟨367, true, (10487/100000)⟩, ⟨679, true, (107409/1000000)⟩, ⟨368, true, (128401/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨67, true, (29409/250000)⟩, ⟨16, true, (160499/1000000)⟩, ⟨26, true, (156549/1000000)⟩, ⟨456, false, (88247/250000)⟩, ⟨126, true, (220363/1000000)⟩, ⟨367, true, (10487/100000)⟩, ⟨679, true, (107409/1000000)⟩, ⟨368, true, (128401/1000000)⟩, ⟨579, true, (26287/250000)⟩, ⟨169, false, (97563/200000)⟩, ⟨237, true, (27499/250000)⟩, ⟨236, true, (98281/1000000)⟩, ⟨689, true, (41771/250000)⟩, ⟨568, true, (7223/40000)⟩, ⟨456, true, (78217/500000)⟩, ⟨578, false, (484229/1000000)⟩, ⟨378, false, (215863/500000)⟩, ⟨357, false, (466791/1000000)⟩, ⟨257, false, (344111/1000000)⟩, ⟨79, true, (15227/125000)⟩, ⟨578, true, (281231/1000000)⟩, ⟨567, true, (71833/500000)⟩, ⟨457, true, (22383/125000)⟩, ⟨357, true, (212649/1000000)⟩, ⟨179, true, (6461/50000)⟩, ⟨123, true, (114583/1000000)⟩, ⟨358, true, (32869/200000)⟩, ⟨38, true, (40117/250000)⟩, ⟨148, true, (363667/1000000)⟩, ⟨146, true, (158789/500000)⟩, ⟨349, true, (94249/250000)⟩, ⟨278, true, (311119/1000000)⟩, ⟨29, true, (357259/1000000)⟩, ⟨269, true, (3577/25000)⟩, ⟨37, true, (208629/1000000)⟩, ⟨467, true, (65789/500000)⟩, ⟨157, true, (54551/500000)⟩, ⟨149, true, (152851/1000000)⟩, ⟨268, true, (47999/500000)⟩, ⟨136, true, (159127/1000000)⟩, ⟨257, true, (156767/1000000)⟩, ⟨789, true, (208371/1000000)⟩, ⟨479, true, (82987/500000)⟩, ⟨379, true, (112431/1000000)⟩, ⟨59, true, (14111/100000)⟩, ⟨489, true, (136343/1000000)⟩, ⟨239, true, (7139/50000)⟩, ⟨146, false, (286879/500000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 46, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 67, 68, 71, 75, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [16, 69, 7, 5, 30, 42, 45], ⟨469, true, (39399/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [17, 70, 8, 6, 53, 16], ⟨568, false, (362253/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [52, 14, 79, 9, 12, 33, 83], ⟨267, true, (64141/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [50, 75, 38, 77, 87, 7], ⟨127, true, (9263/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [51, 76, 39, 78, 53, 7], ⟨457, false, (284997/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [14, 11, 29, 77, 98, 7, 37], ⟨27, true, (160213/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [15, 12, 30, 78, 31, 17, 52], ⟨237, true, (110353/1000000)⟩⟩, ⟨.polynomial 66, [1, 97, 47], ⟨25, true, (20499/50000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (20499/50000)⟩, ⟨237, true, (110353/1000000)⟩, ⟨27, true, (160213/1000000)⟩, ⟨457, false, (284997/1000000)⟩, ⟨127, true, (9263/62500)⟩, ⟨267, true, (64141/500000)⟩, ⟨568, false, (362253/1000000)⟩, ⟨469, true, (39399/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 68, [42, 27, 51], ⟨39, true, (110719/250000)⟩⟩, ⟨.polynomial 69, [100, 99, 31], ⟨45, true, (45633/125000)⟩⟩, ⟨.polynomial 105, [100, 10, 31], ⟨56, true, (177151/500000)⟩⟩, ⟨.polynomial 70, [12, 98, 82], ⟨18, true, (346499/1000000)⟩⟩, ⟨.polynomial 71, [12, 99, 81], ⟨78, true, (75909/250000)⟩⟩, ⟨.polynomial 72, [96, 95, 27], ⟨245, true, (171217/500000)⟩⟩, ⟨.polynomial 73, [73, 97, 18], ⟨146, false, (140783/250000)⟩⟩, ⟨.polynomial 74, [98, 12, 50], ⟨247, true, (17643/50000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (17643/50000)⟩, ⟨146, false, (140783/250000)⟩, ⟨245, true, (171217/500000)⟩, ⟨78, true, (75909/250000)⟩, ⟨18, true, (346499/1000000)⟩, ⟨56, true, (177151/500000)⟩, ⟨45, true, (45633/125000)⟩, ⟨39, true, (110719/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 106, [99, 49, 15], ⟨249, true, (17323/40000)⟩⟩, ⟨.polynomial 75, [57, 13, 53], ⟨125, true, (414077/1000000)⟩⟩, ⟨.polynomial 76, [100, 56, 31], ⟨258, true, (369573/1000000)⟩⟩, ⟨.polynomial 78, [16, 57, 88], ⟨278, true, (1983/6250)⟩⟩, ⟨.polynomial 107, [58, 53, 32], ⟨289, true, (203081/500000)⟩⟩, ⟨.polynomial 80, [60, 28, 92], ⟨138, true, (23783/62500)⟩⟩, ⟨.polynomial 81, [27, 29, 91], ⟨378, true, (326271/1000000)⟩⟩, ⟨.polynomial 82, [30, 100, 35], ⟨389, true, (77697/200000)⟩⟩]
def state29 : List Endpoint := [⟨389, true, (77697/200000)⟩, ⟨378, true, (326271/1000000)⟩, ⟨138, true, (23783/62500)⟩, ⟨289, true, (203081/500000)⟩, ⟨278, true, (1983/6250)⟩, ⟨258, true, (369573/1000000)⟩, ⟨125, true, (414077/1000000)⟩, ⟨249, true, (17323/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 84, [60, 45, 96], ⟨156, true, (43221/125000)⟩⟩, ⟨.polynomial 85, [61, 45, 95], ⟨158, true, (483333/1000000)⟩⟩, ⟨.polynomial 108, [96, 50, 67], ⟨189, true, (430591/1000000)⟩⟩, ⟨.polynomial 109, [121, 116, 19, 54, 90], ⟨28, true, (29739/200000)⟩⟩, ⟨.polynomial 86, [117, 116, 72, 16, 88], ⟨15, true, (6471/50000)⟩⟩, ⟨.polynomial 3, [119, 115, 73, 16, 90], ⟨79, true, (3063/25000)⟩⟩, ⟨.polynomial 87, [124, 11, 22, 115, 96], ⟨235, true, (69451/500000)⟩⟩, ⟨.polynomial 7, [125, 7, 22, 116, 93], ⟨239, true, (31259/200000)⟩⟩]
def state30 : List Endpoint := [⟨239, true, (31259/200000)⟩, ⟨235, true, (69451/500000)⟩, ⟨79, true, (3063/25000)⟩, ⟨15, true, (6471/50000)⟩, ⟨28, true, (29739/200000)⟩, ⟨189, true, (430591/1000000)⟩, ⟨158, true, (483333/1000000)⟩, ⟨156, true, (43221/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨239, true, (31259/200000)⟩, ⟨235, true, (69451/500000)⟩, ⟨79, true, (3063/25000)⟩, ⟨15, true, (6471/50000)⟩, ⟨28, true, (29739/200000)⟩, ⟨189, true, (430591/1000000)⟩, ⟨158, true, (483333/1000000)⟩, ⟨156, true, (43221/125000)⟩, ⟨378, true, (326271/1000000)⟩, ⟨138, true, (23783/62500)⟩, ⟨289, true, (203081/500000)⟩, ⟨278, true, (1983/6250)⟩, ⟨125, true, (414077/1000000)⟩, ⟨249, true, (17323/40000)⟩, ⟨247, true, (17643/50000)⟩, ⟨146, false, (140783/250000)⟩, ⟨245, true, (171217/500000)⟩, ⟨78, true, (75909/250000)⟩, ⟨18, true, (346499/1000000)⟩, ⟨56, true, (177151/500000)⟩, ⟨45, true, (45633/125000)⟩, ⟨25, true, (20499/50000)⟩, ⟨237, true, (110353/1000000)⟩, ⟨457, false, (284997/1000000)⟩, ⟨267, true, (64141/500000)⟩, ⟨568, false, (362253/1000000)⟩, ⟨469, true, (39399/200000)⟩, ⟨126, true, (220363/1000000)⟩, ⟨367, true, (10487/100000)⟩, ⟨679, true, (107409/1000000)⟩, ⟨368, true, (128401/1000000)⟩, ⟨579, true, (26287/250000)⟩, ⟨236, true, (98281/1000000)⟩, ⟨568, true, (7223/40000)⟩, ⟨456, true, (78217/500000)⟩, ⟨357, false, (466791/1000000)⟩, ⟨257, false, (344111/1000000)⟩, ⟨567, true, (71833/500000)⟩, ⟨357, true, (212649/1000000)⟩, ⟨179, true, (6461/50000)⟩, ⟨123, true, (114583/1000000)⟩, ⟨358, true, (32869/200000)⟩, ⟨148, true, (363667/1000000)⟩, ⟨146, true, (158789/500000)⟩, ⟨269, true, (3577/25000)⟩, ⟨149, true, (152851/1000000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 36, 37, 38, 39, 40, 43, 45, 46, 49, 50, 53, 55, 56, 57, 58, 60, 61, 65, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [40, 77, 83, 78, 49], ⟨234, true, (114733/1000000)⟩⟩, ⟨.polynomial 9, [0, 44, 82, 79, 58], ⟨346, true, (115207/1000000)⟩⟩, ⟨.polynomial 110, [18, 47, 84, 75, 58], ⟨145, true, (133353/1000000)⟩⟩, ⟨.polynomial 88, [77, 48, 76, 45, 50], ⟨489, true, (7849/50000)⟩⟩, ⟨.polynomial 111, [94, 78, 24, 45, 63], ⟨345, true, (3133/25000)⟩⟩, ⟨.polynomial 89, [25, 76, 8, 78, 52], ⟨59, true, (37571/250000)⟩⟩, ⟨.polynomial 11, [22, 77, 18, 79, 53], ⟨259, true, (1437/6250)⟩⟩, ⟨.polynomial 12, [2, 78, 83, 80, 54], ⟨359, true, (200983/1000000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (200983/1000000)⟩, ⟨259, true, (1437/6250)⟩, ⟨59, true, (37571/250000)⟩, ⟨345, true, (3133/25000)⟩, ⟨489, true, (7849/50000)⟩, ⟨145, true, (133353/1000000)⟩, ⟨346, true, (115207/1000000)⟩, ⟨234, true, (114733/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 90, [42, 79, 81, 15, 55], ⟨569, true, (15263/100000)⟩⟩, ⟨.polynomial 91, [83, 80, 82, 15, 56], ⟨589, true, (4379/25000)⟩⟩, ⟨.polynomial 92, [92, 80, 37, 82, 25], ⟨127, true, (30201/200000)⟩⟩, ⟨.polynomial 93, [30, 80, 96, 18, 36], ⟨16, true, (89863/500000)⟩⟩, ⟨.polynomial 112, [31, 79, 97, 49, 37], ⟨67, true, (127841/1000000)⟩⟩, ⟨.polynomial 20, [35, 7, 92, 103, 13, 101, 78], ⟨379, true, (117341/1000000)⟩⟩, ⟨.polynomial 21, [28, 8, 93, 34, 27, 102, 79], ⟨479, true, (184429/1000000)⟩⟩, ⟨.polynomial 22, [26, 9, 25, 103, 94, 102, 80], ⟨789, true, (217387/1000000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (217387/1000000)⟩, ⟨479, true, (184429/1000000)⟩, ⟨379, true, (117341/1000000)⟩, ⟨67, true, (127841/1000000)⟩, ⟨16, true, (89863/500000)⟩, ⟨127, true, (30201/200000)⟩, ⟨589, true, (4379/25000)⟩, ⟨569, true, (15263/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 94, [84, 106, 24, 19, 25, 104, 75], ⟨137, true, (145421/1000000)⟩⟩, ⟨.polynomial 24, [48, 21, 96, 104, 10, 34, 75], ⟨257, true, (171123/1000000)⟩⟩, ⟨.polynomial 95, [88, 17, 46, 100, 1, 99, 64], ⟨136, true, (3303/20000)⟩⟩, ⟨.polynomial 96, [61, 51, 28, 100, 96, 46, 70], ⟨268, true, (20907/200000)⟩⟩, ⟨.polynomial 98, [17, 99, 91, 34, 93, 9, 56], ⟨149, true, (34443/200000)⟩⟩, ⟨.polynomial 27, [109, 31, 38, 14, 108, 100, 84], ⟨578, true, (37381/125000)⟩⟩, ⟨.polynomial 28, [65, 101, 92, 35, 94, 66, 76], ⟨467, true, (28881/200000)⟩⟩, ⟨.polynomial 29, [95, 33, 91, 36, 65, 102, 77], ⟨478, true, (194359/1000000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (194359/1000000)⟩, ⟨467, true, (28881/200000)⟩, ⟨578, true, (37381/125000)⟩, ⟨149, true, (34443/200000)⟩, ⟨268, true, (20907/200000)⟩, ⟨136, true, (3303/20000)⟩, ⟨257, true, (171123/1000000)⟩, ⟨137, true, (145421/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 113, [42, 55, 29, 112, 110, 2, 82], ⟨157, true, (23797/200000)⟩⟩, ⟨.polynomial 114, [46, 92, 7, 110, 113, 5, 50], ⟨27, true, (176021/1000000)⟩⟩, ⟨.polynomial 100, [116, 93, 64, 111, 114, 56, 51], ⟨37, true, (56289/250000)⟩⟩, ⟨.polynomial 115, [1, 115, 9], ⟨25, true, (27509/62500)⟩⟩, ⟨.polynomial 43, [116, 15, 65], ⟨56, true, (364507/1000000)⟩⟩, ⟨.polynomial 44, [117, 88, 7], ⟨78, false, (484447/1000000)⟩⟩, ⟨.polynomial 44, [118, 47, 8], ⟨58, true, (173921/250000)⟩⟩, ⟨.polynomial 45, [19, 116, 100], ⟨18, true, (182863/500000)⟩⟩]
def state34 : List Endpoint := [⟨18, true, (182863/500000)⟩, ⟨58, true, (173921/250000)⟩, ⟨78, false, (484447/1000000)⟩, ⟨56, true, (364507/1000000)⟩, ⟨25, true, (27509/62500)⟩, ⟨37, true, (56289/250000)⟩, ⟨27, true, (176021/1000000)⟩, ⟨157, true, (23797/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨18, true, (182863/500000)⟩, ⟨58, true, (173921/250000)⟩, ⟨78, false, (484447/1000000)⟩, ⟨56, true, (364507/1000000)⟩, ⟨25, true, (27509/62500)⟩, ⟨37, true, (56289/250000)⟩, ⟨27, true, (176021/1000000)⟩, ⟨157, true, (23797/200000)⟩, ⟨478, true, (194359/1000000)⟩, ⟨467, true, (28881/200000)⟩, ⟨149, true, (34443/200000)⟩, ⟨268, true, (20907/200000)⟩, ⟨136, true, (3303/20000)⟩, ⟨257, true, (171123/1000000)⟩, ⟨789, true, (217387/1000000)⟩, ⟨479, true, (184429/1000000)⟩, ⟨379, true, (117341/1000000)⟩, ⟨67, true, (127841/1000000)⟩, ⟨127, true, (30201/200000)⟩, ⟨589, true, (4379/25000)⟩, ⟨569, true, (15263/100000)⟩, ⟨359, true, (200983/1000000)⟩, ⟨259, true, (1437/6250)⟩, ⟨59, true, (37571/250000)⟩, ⟨489, true, (7849/50000)⟩, ⟨145, true, (133353/1000000)⟩, ⟨346, true, (115207/1000000)⟩, ⟨234, true, (114733/1000000)⟩, ⟨239, true, (31259/200000)⟩, ⟨235, true, (69451/500000)⟩, ⟨79, true, (3063/25000)⟩, ⟨378, true, (326271/1000000)⟩, ⟨146, false, (140783/250000)⟩, ⟨245, true, (171217/500000)⟩, ⟨45, true, (45633/125000)⟩, ⟨457, false, (284997/1000000)⟩, ⟨267, true, (64141/500000)⟩, ⟨469, true, (39399/200000)⟩, ⟨126, true, (220363/1000000)⟩, ⟨679, true, (107409/1000000)⟩, ⟨568, true, (7223/40000)⟩, ⟨357, false, (466791/1000000)⟩, ⟨179, true, (6461/50000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 40, 47, 48, 52, 55, 56, 58, 59, 61, 65, 67, 71, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [17, 81, 63], ⟨78, true, (313841/1000000)⟩⟩, ⟨.polynomial 103, [18, 31, 40], ⟨69, true, (35777/100000)⟩⟩, ⟨.polynomial 49, [79, 38, 11], ⟨247, true, (365687/1000000)⟩⟩, ⟨.polynomial 50, [79, 14, 43], ⟨258, true, (37811/100000)⟩⟩, ⟨.polynomial 104, [22, 79, 46], ⟨129, true, (14929/40000)⟩⟩, ⟨.polynomial 51, [41, 16, 68], ⟨278, true, (325817/1000000)⟩⟩, ⟨.polynomial 53, [32, 77, 43], ⟨349, true, (202601/500000)⟩⟩, ⟨.polynomial 54, [75, 16, 73], ⟨146, true, (66081/200000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (66081/200000)⟩, ⟨349, true, (202601/500000)⟩, ⟨278, true, (325817/1000000)⟩, ⟨129, true, (14929/40000)⟩, ⟨258, true, (37811/100000)⟩, ⟨247, true, (365687/1000000)⟩, ⟨69, true, (35777/100000)⟩, ⟨78, true, (313841/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [76, 16, 72], ⟨148, true, (380359/1000000)⟩⟩, ⟨.polynomial 116, [7, 68], ⟨269, true, (156473/1000000)⟩⟩, ⟨.polynomial 59, [41, 12], ⟨38, true, (171763/1000000)⟩⟩, ⟨.polynomial 60, [42, 52], ⟨358, true, (88697/500000)⟩⟩, ⟨.polynomial 61, [39], ⟨123, true, (114733/1000000)⟩⟩, ⟨.polynomial 62, [38], ⟨134, false, (866647/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [75, 27, 97, 20, 96, 9, 81], ⟨179, true, (130769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [74, 90, 45, 21, 100, 44, 36], ⟨357, true, (44409/200000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (44409/200000)⟩, ⟨179, true, (130769/1000000)⟩, ⟨134, false, (866647/1000000)⟩, ⟨123, true, (114733/1000000)⟩, ⟨358, true, (88697/500000)⟩, ⟨38, true, (171763/1000000)⟩, ⟨269, true, (156473/1000000)⟩, ⟨148, true, (380359/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [75, 91, 46, 22, 50, 49, 85], ⟨457, true, (95027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [76, 92, 47, 23, 20, 93, 37], ⟨567, true, (4847/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [77, 93, 48, 24, 19, 14, 37], ⟨578, true, (4726/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [74, 0, 18, 102, 74], ⟨78, false, (481031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [75, 1, 19, 103, 43, 100], ⟨79, true, (127447/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [76, 2, 20, 104, 82, 17], ⟨257, false, (65921/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [77, 3, 21, 105, 80, 70, 95], ⟨347, false, (603011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [78, 4, 22, 106, 80, 11], ⟨357, false, (450831/1000000)⟩⟩]
def state37 : List Endpoint := [⟨357, false, (450831/1000000)⟩, ⟨347, false, (603011/1000000)⟩, ⟨257, false, (65921/200000)⟩, ⟨79, true, (127447/1000000)⟩, ⟨78, false, (481031/1000000)⟩, ⟨578, true, (4726/15625)⟩, ⟨567, true, (4847/31250)⟩, ⟨457, true, (95027/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [79, 5, 23, 107, 80, 71], ⟨378, false, (26951/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [80, 6, 24, 108, 80], ⟨578, false, (234827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 89, 107, 43, 60, 9, 96], ⟨456, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 90, 108, 44, 28, 8], ⟨568, true, (12061/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 91, 109, 45, 108, 42], ⟨689, true, (88101/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 0, 27, 110, 115, 108, 57], ⟨236, true, (19943/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [84, 44, 9, 29, 116, 109, 58], ⟨237, true, (115663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [84, 23, 69, 108, 58, 105], ⟨346, true, (58443/500000)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (58443/500000)⟩, ⟨237, true, (115663/1000000)⟩, ⟨236, true, (19943/200000)⟩, ⟨689, true, (88101/500000)⟩, ⟨568, true, (12061/62500)⟩, ⟨456, true, (164363/1000000)⟩, ⟨578, false, (234827/500000)⟩, ⟨378, false, (26951/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 100, 50, 29, 54, 101, 99], ⟨579, true, (107527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [76, 42, 69, 110, 112, 106, 64], ⟨368, true, (64973/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [85, 6, 45, 110, 109, 1, 48], ⟨679, true, (108851/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [85, 20, 110, 53, 5, 47, 106], ⟨367, true, (106183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [13, 45, 0, 4, 23, 114, 54], ⟨126, true, (44753/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [14, 46, 1, 5, 85, 72], ⟨456, false, (347611/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [13, 101, 4, 2, 31, 53, 62], ⟨469, true, (43757/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [14, 102, 5, 3, 86, 13], ⟨568, false, (352791/1000000)⟩⟩]
def state39 : List Endpoint := [⟨568, false, (352791/1000000)⟩, ⟨469, true, (43757/200000)⟩, ⟨456, false, (347611/1000000)⟩, ⟨126, true, (44753/200000)⟩, ⟨367, true, (106183/1000000)⟩, ⟨679, true, (108851/1000000)⟩, ⟨368, true, (64973/500000)⟩, ⟨579, true, (107527/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨568, false, (352791/1000000)⟩, ⟨469, true, (43757/200000)⟩, ⟨456, false, (347611/1000000)⟩, ⟨126, true, (44753/200000)⟩, ⟨367, true, (106183/1000000)⟩, ⟨679, true, (108851/1000000)⟩, ⟨368, true, (64973/500000)⟩, ⟨579, true, (107527/1000000)⟩, ⟨237, true, (115663/1000000)⟩, ⟨236, true, (19943/200000)⟩, ⟨689, true, (88101/500000)⟩, ⟨568, true, (12061/62500)⟩, ⟨456, true, (164363/1000000)⟩, ⟨357, false, (450831/1000000)⟩, ⟨257, false, (65921/200000)⟩, ⟨79, true, (127447/1000000)⟩, ⟨78, false, (481031/1000000)⟩, ⟨578, true, (4726/15625)⟩, ⟨567, true, (4847/31250)⟩, ⟨457, true, (95027/500000)⟩, ⟨357, true, (44409/200000)⟩, ⟨179, true, (130769/1000000)⟩, ⟨134, false, (866647/1000000)⟩, ⟨123, true, (114733/1000000)⟩, ⟨358, true, (88697/500000)⟩, ⟨38, true, (171763/1000000)⟩, ⟨269, true, (156473/1000000)⟩, ⟨148, true, (380359/1000000)⟩, ⟨146, true, (66081/200000)⟩, ⟨278, true, (325817/1000000)⟩, ⟨78, true, (313841/1000000)⟩, ⟨18, true, (182863/500000)⟩, ⟨25, true, (27509/62500)⟩, ⟨37, true, (56289/250000)⟩, ⟨157, true, (23797/200000)⟩, ⟨467, true, (28881/200000)⟩, ⟨149, true, (34443/200000)⟩, ⟨268, true, (20907/200000)⟩, ⟨136, true, (3303/20000)⟩, ⟨257, true, (171123/1000000)⟩, ⟨789, true, (217387/1000000)⟩, ⟨379, true, (117341/1000000)⟩, ⟨67, true, (127841/1000000)⟩, ⟨59, true, (37571/250000)⟩, ⟨146, false, (140783/250000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 39, 40, 44, 45, 47, 49, 50, 51, 52, 53, 54, 56, 57, 63, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [47, 10, 73, 6, 8, 29, 77], ⟨267, true, (4129/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [45, 69, 36, 71, 81, 4], ⟨127, true, (75783/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [46, 70, 37, 72, 48, 4], ⟨457, false, (139767/500000)⟩⟩, ⟨.polynomial 117, [36, 88, 23], ⟨35, true, (540201/1000000)⟩⟩, ⟨.polynomial 68, [37, 19, 45], ⟨39, true, (58743/125000)⟩⟩, ⟨.polynomial 69, [91, 90, 24], ⟨45, true, (188027/500000)⟩⟩, ⟨.polynomial 105, [91, 48, 24], ⟨56, true, (75189/200000)⟩⟩, ⟨.polynomial 118, [92, 37, 24], ⟨58, true, (141861/200000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (141861/200000)⟩, ⟨56, true, (75189/200000)⟩, ⟨45, true, (188027/500000)⟩, ⟨39, true, (58743/125000)⟩, ⟨35, true, (540201/1000000)⟩, ⟨457, false, (139767/500000)⟩, ⟨127, true, (75783/500000)⟩, ⟨267, true, (4129/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [87, 86, 20], ⟨245, true, (350363/1000000)⟩⟩, ⟨.polynomial 73, [64, 88, 12], ⟨146, false, (55973/100000)⟩⟩, ⟨.polynomial 74, [89, 9, 45], ⟨247, true, (369533/1000000)⟩⟩, ⟨.polynomial 106, [90, 37, 12], ⟨249, true, (234129/500000)⟩⟩, ⟨.polynomial 75, [51, 10, 46], ⟨125, true, (220837/500000)⟩⟩, ⟨.polynomial 76, [91, 50, 24], ⟨258, true, (390511/1000000)⟩⟩, ⟨.polynomial 78, [13, 51, 79], ⟨278, true, (329663/1000000)⟩⟩, ⟨.polynomial 107, [52, 41, 25], ⟨289, true, (43721/100000)⟩⟩]
def state41 : List Endpoint := [⟨289, true, (43721/100000)⟩, ⟨278, true, (329663/1000000)⟩, ⟨258, true, (390511/1000000)⟩, ⟨125, true, (220837/500000)⟩, ⟨249, true, (234129/500000)⟩, ⟨247, true, (369533/1000000)⟩, ⟨146, false, (55973/100000)⟩, ⟨245, true, (350363/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 80, [54, 22, 83], ⟨138, true, (6064/15625)⟩⟩, ⟨.polynomial 81, [21, 23, 82], ⟨378, true, (329129/1000000)⟩⟩, ⟨.polynomial 82, [24, 91, 28], ⟨389, true, (99787/250000)⟩⟩, ⟨.polynomial 84, [53, 37, 87], ⟨156, true, (367089/1000000)⟩⟩, ⟨.polynomial 85, [54, 37, 86], ⟨158, true, (514449/1000000)⟩⟩, ⟨.polynomial 108, [87, 42, 61], ⟨189, true, (110289/250000)⟩⟩, ⟨.polynomial 109, [109, 14, 54, 47, 81], ⟨28, true, (161513/1000000)⟩⟩, ⟨.polynomial 86, [15, 107, 66, 54, 79], ⟨15, true, (8623/62500)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (8623/62500)⟩, ⟨28, true, (161513/1000000)⟩, ⟨189, true, (110289/250000)⟩, ⟨158, true, (514449/1000000)⟩, ⟨156, true, (367089/1000000)⟩, ⟨389, true, (99787/250000)⟩, ⟨378, true, (329129/1000000)⟩, ⟨138, true, (6064/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [111, 10, 56, 105, 86], ⟨235, true, (148007/1000000)⟩⟩, ⟨.polynomial 7, [112, 6, 20, 106, 83], ⟨239, true, (40847/250000)⟩⟩, ⟨.polynomial 8, [49, 101, 107, 102, 74], ⟨234, true, (57377/500000)⟩⟩, ⟨.polynomial 9, [0, 55, 106, 103, 82], ⟨346, true, (58447/500000)⟩⟩, ⟨.polynomial 110, [19, 64, 108, 99, 82], ⟨145, true, (35619/250000)⟩⟩, ⟨.polynomial 88, [101, 65, 100, 56, 75], ⟨489, true, (167939/1000000)⟩⟩, ⟨.polynomial 111, [26, 102, 24, 54, 87], ⟨345, true, (133427/1000000)⟩⟩, ⟨.polynomial 89, [25, 100, 7, 102, 77], ⟨59, true, (78111/500000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (78111/500000)⟩, ⟨345, true, (133427/1000000)⟩, ⟨489, true, (167939/1000000)⟩, ⟨145, true, (35619/250000)⟩, ⟨346, true, (58447/500000)⟩, ⟨234, true, (57377/500000)⟩, ⟨239, true, (40847/250000)⟩, ⟨235, true, (148007/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 11, [23, 101, 19, 103, 78], ⟨259, true, (240717/1000000)⟩⟩, ⟨.polynomial 12, [2, 102, 107, 104, 79], ⟨359, true, (203447/1000000)⟩⟩, ⟨.polynomial 90, [46, 103, 105, 14, 80], ⟨569, true, (161519/1000000)⟩⟩, ⟨.polynomial 91, [107, 104, 106, 14, 81], ⟨589, true, (23077/125000)⟩⟩, ⟨.polynomial 92, [116, 104, 39, 106, 26], ⟨127, true, (19061/125000)⟩⟩, ⟨.polynomial 93, [30, 104, 120, 17, 37], ⟨16, true, (6121/31250)⟩⟩, ⟨.polynomial 112, [31, 103, 121, 56, 38], ⟨67, true, (13999/100000)⟩⟩, ⟨.polynomial 119, [31, 104, 122, 56, 55], ⟨568, true, (19561/100000)⟩⟩]
def state44 : List Endpoint := [⟨568, true, (19561/100000)⟩, ⟨67, true, (13999/100000)⟩, ⟨16, true, (6121/31250)⟩, ⟨127, true, (19061/125000)⟩, ⟨589, true, (23077/125000)⟩, ⟨569, true, (161519/1000000)⟩, ⟨359, true, (203447/1000000)⟩, ⟨259, true, (240717/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨568, true, (19561/100000)⟩, ⟨67, true, (13999/100000)⟩, ⟨16, true, (6121/31250)⟩, ⟨127, true, (19061/125000)⟩, ⟨589, true, (23077/125000)⟩, ⟨569, true, (161519/1000000)⟩, ⟨359, true, (203447/1000000)⟩, ⟨259, true, (240717/1000000)⟩, ⟨59, true, (78111/500000)⟩, ⟨489, true, (167939/1000000)⟩, ⟨145, true, (35619/250000)⟩, ⟨346, true, (58447/500000)⟩, ⟨234, true, (57377/500000)⟩, ⟨239, true, (40847/250000)⟩, ⟨235, true, (148007/1000000)⟩, ⟨15, true, (8623/62500)⟩, ⟨28, true, (161513/1000000)⟩, ⟨189, true, (110289/250000)⟩, ⟨378, true, (329129/1000000)⟩, ⟨138, true, (6064/15625)⟩, ⟨289, true, (43721/100000)⟩, ⟨278, true, (329663/1000000)⟩, ⟨249, true, (234129/500000)⟩, ⟨247, true, (369533/1000000)⟩, ⟨146, false, (55973/100000)⟩, ⟨245, true, (350363/1000000)⟩, ⟨58, true, (141861/200000)⟩, ⟨45, true, (188027/500000)⟩, ⟨35, true, (540201/1000000)⟩, ⟨457, false, (139767/500000)⟩, ⟨267, true, (4129/31250)⟩, ⟨568, false, (352791/1000000)⟩, ⟨469, true, (43757/200000)⟩, ⟨126, true, (44753/200000)⟩, ⟨367, true, (106183/1000000)⟩, ⟨679, true, (108851/1000000)⟩, ⟨368, true, (64973/500000)⟩, ⟨579, true, (107527/1000000)⟩, ⟨237, true, (115663/1000000)⟩, ⟨236, true, (19943/200000)⟩, ⟨357, false, (450831/1000000)⟩, ⟨257, false, (65921/200000)⟩, ⟨79, true, (127447/1000000)⟩, ⟨567, true, (4847/31250)⟩, ⟨357, true, (44409/200000)⟩, ⟨179, true, (130769/1000000)⟩, ⟨134, false, (866647/1000000)⟩, ⟨269, true, (156473/1000000)⟩, ⟨148, true, (380359/1000000)⟩, ⟨146, true, (66081/200000)⟩, ⟨78, true, (313841/1000000)⟩, ⟨18, true, (182863/500000)⟩, ⟨25, true, (27509/62500)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 58, 60, 61, 62, 66, 67, 68, 70, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 20, [38, 8, 85, 28, 13, 93, 71], ⟨379, true, (60509/500000)⟩⟩, ⟨.polynomial 21, [24, 9, 86, 28, 23, 94, 72], ⟨479, true, (24683/125000)⟩⟩, ⟨.polynomial 22, [23, 10, 22, 95, 87, 28, 73], ⟨789, true, (14323/62500)⟩⟩, ⟨.polynomial 94, [77, 31, 21, 18, 22, 96, 68], ⟨137, true, (4697/31250)⟩⟩, ⟨.polynomial 24, [41, 20, 89, 30, 11, 54, 68], ⟨257, true, (90633/500000)⟩⟩, ⟨.polynomial 95, [81, 17, 39, 93, 1, 92, 58], ⟨136, true, (167479/1000000)⟩⟩, ⟨.polynomial 96, [54, 45, 25, 93, 89, 39, 52], ⟨268, true, (54711/500000)⟩⟩, ⟨.polynomial 98, [17, 92, 84, 30, 86, 10, 48], ⟨149, true, (187491/1000000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (187491/1000000)⟩, ⟨268, true, (54711/500000)⟩, ⟨136, true, (167479/1000000)⟩, ⟨257, true, (90633/500000)⟩, ⟨137, true, (4697/31250)⟩, ⟨789, true, (14323/62500)⟩, ⟨479, true, (24683/125000)⟩, ⟨379, true, (60509/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [37, 77, 35, 93, 102, 15, 30], ⟨57, false, (221107/1000000)⟩⟩, ⟨.polynomial 27, [102, 29, 59, 16, 35, 94, 78], ⟨578, true, (316501/1000000)⟩⟩, ⟨.polynomial 28, [59, 95, 86, 32, 88, 57, 70], ⟨467, true, (77163/500000)⟩⟩, ⟨.polynomial 29, [89, 31, 85, 33, 59, 96, 71], ⟨478, true, (103879/500000)⟩⟩, ⟨.polynomial 113, [63, 49, 29, 105, 104, 2, 76], ⟨157, true, (125257/1000000)⟩⟩, ⟨.polynomial 114, [65, 86, 8, 104, 106, 6, 44], ⟨27, true, (12041/62500)⟩⟩, ⟨.polynomial 100, [42, 87, 58, 105, 107, 50, 45], ⟨37, true, (29399/125000)⟩⟩, ⟨.polynomial 115, [1, 108, 10], ⟨25, true, (233461/500000)⟩⟩]
def state46 : List Endpoint := [⟨25, true, (233461/500000)⟩, ⟨37, true, (29399/125000)⟩, ⟨27, true, (12041/62500)⟩, ⟨157, true, (125257/1000000)⟩, ⟨478, true, (103879/500000)⟩, ⟨467, true, (77163/500000)⟩, ⟨578, true, (316501/1000000)⟩, ⟨57, false, (221107/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [1, 109, 60], ⟨35, true, (550237/1000000)⟩⟩, ⟨.polynomial 43, [110, 18, 60], ⟨56, true, (194047/500000)⟩⟩, ⟨.polynomial 44, [111, 83, 8], ⟨78, false, (233497/500000)⟩⟩, ⟨.polynomial 44, [112, 69, 9], ⟨58, true, (361671/500000)⟩⟩, ⟨.polynomial 45, [22, 111, 95], ⟨18, true, (23867/62500)⟩⟩, ⟨.polynomial 46, [22, 112, 94], ⟨78, true, (32599/100000)⟩⟩, ⟨.polynomial 103, [23, 64, 57], ⟨69, true, (11759/31250)⟩⟩, ⟨.polynomial 49, [110, 53, 12], ⟨247, true, (189727/500000)⟩⟩]
def state47 : List Endpoint := [⟨247, true, (189727/500000)⟩, ⟨69, true, (11759/31250)⟩, ⟨78, true, (32599/100000)⟩, ⟨18, true, (23867/62500)⟩, ⟨58, true, (361671/500000)⟩, ⟨78, false, (233497/500000)⟩, ⟨56, true, (194047/500000)⟩, ⟨35, true, (550237/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [110, 17, 24], ⟨258, true, (24877/62500)⟩⟩, ⟨.polynomial 51, [55, 18, 98], ⟨278, true, (6691/20000)⟩⟩, ⟨.polynomial 53, [37, 107, 58], ⟨349, true, (428679/1000000)⟩⟩, ⟨.polynomial 120, [67, 45, 17], ⟨358, true, (194799/1000000)⟩⟩, ⟨.polynomial 54, [106, 17, 104], ⟨146, true, (170163/500000)⟩⟩, ⟨.polynomial 55, [107, 17, 103], ⟨148, true, (196879/500000)⟩⟩, ⟨.polynomial 121, [104, 75, 27], ⟨189, true, (452937/1000000)⟩⟩, ⟨.polynomial 116, [8, 100], ⟨269, true, (41143/250000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (41143/250000)⟩, ⟨189, true, (452937/1000000)⟩, ⟨148, true, (196879/500000)⟩, ⟨146, true, (170163/500000)⟩, ⟨358, true, (194799/1000000)⟩, ⟨349, true, (428679/1000000)⟩, ⟨278, true, (6691/20000)⟩, ⟨258, true, (24877/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨269, true, (41143/250000)⟩, ⟨189, true, (452937/1000000)⟩, ⟨148, true, (196879/500000)⟩, ⟨146, true, (170163/500000)⟩, ⟨358, true, (194799/1000000)⟩, ⟨349, true, (428679/1000000)⟩, ⟨278, true, (6691/20000)⟩, ⟨258, true, (24877/62500)⟩, ⟨247, true, (189727/500000)⟩, ⟨69, true, (11759/31250)⟩, ⟨78, true, (32599/100000)⟩, ⟨18, true, (23867/62500)⟩, ⟨58, true, (361671/500000)⟩, ⟨78, false, (233497/500000)⟩, ⟨56, true, (194047/500000)⟩, ⟨35, true, (550237/1000000)⟩, ⟨25, true, (233461/500000)⟩, ⟨37, true, (29399/125000)⟩, ⟨27, true, (12041/62500)⟩, ⟨157, true, (125257/1000000)⟩, ⟨467, true, (77163/500000)⟩, ⟨57, false, (221107/1000000)⟩, ⟨149, true, (187491/1000000)⟩, ⟨268, true, (54711/500000)⟩, ⟨136, true, (167479/1000000)⟩, ⟨257, true, (90633/500000)⟩, ⟨789, true, (14323/62500)⟩, ⟨479, true, (24683/125000)⟩, ⟨379, true, (60509/500000)⟩, ⟨67, true, (13999/100000)⟩, ⟨127, true, (19061/125000)⟩, ⟨589, true, (23077/125000)⟩, ⟨569, true, (161519/1000000)⟩, ⟨359, true, (203447/1000000)⟩, ⟨259, true, (240717/1000000)⟩, ⟨59, true, (78111/500000)⟩, ⟨489, true, (167939/1000000)⟩, ⟨145, true, (35619/250000)⟩, ⟨234, true, (57377/500000)⟩, ⟨239, true, (40847/250000)⟩, ⟨235, true, (148007/1000000)⟩, ⟨378, true, (329129/1000000)⟩, ⟨146, false, (55973/100000)⟩, ⟨245, true, (350363/1000000)⟩, ⟨45, true, (188027/500000)⟩, ⟨457, false, (139767/500000)⟩, ⟨267, true, (4129/31250)⟩, ⟨126, true, (44753/200000)⟩, ⟨79, true, (127447/1000000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 50, 56, 57, 59, 61, 62, 65, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 59, [41, 13], ⟨38, true, (178883/1000000)⟩⟩, ⟨.polynomial 61, [39], ⟨123, true, (57377/500000)⟩⟩, ⟨.polynomial 62, [39], ⟨134, false, (214381/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [68, 84, 51, 21, 18, 43, 36], ⟨357, true, (115777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [69, 85, 52, 22, 48, 47, 79], ⟨457, true, (4893/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [70, 86, 53, 23, 19, 87, 37], ⟨567, true, (81807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [71, 87, 54, 24, 18, 13, 37], ⟨578, true, (79729/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [68, 0, 17, 96, 68], ⟨78, false, (464579/1000000)⟩⟩]
def state49 : List Endpoint := [⟨78, false, (464579/1000000)⟩, ⟨578, true, (79729/250000)⟩, ⟨567, true, (81807/500000)⟩, ⟨457, true, (4893/25000)⟩, ⟨357, true, (115777/500000)⟩, ⟨134, false, (214381/250000)⟩, ⟨123, true, (57377/500000)⟩, ⟨38, true, (178883/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [69, 1, 18, 97, 43, 94], ⟨79, true, (131739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [70, 2, 19, 98, 76, 16], ⟨257, false, (317927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [71, 3, 20, 99, 74, 64, 89], ⟨347, false, (597887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 4, 21, 100, 74, 15], ⟨357, false, (87367/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 5, 22, 101, 74, 65], ⟨378, false, (430791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [74, 6, 23, 102, 74], ⟨578, false, (91501/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 7, 24, 103, 102, 87, 15], ⟨179, true, (13119/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [7, 84, 102, 44, 36, 76], ⟨56, false, (569841/1000000)⟩⟩]
def state50 : List Endpoint := [⟨56, false, (569841/1000000)⟩, ⟨179, true, (13119/100000)⟩, ⟨578, false, (91501/200000)⟩, ⟨378, false, (430791/1000000)⟩, ⟨357, false, (87367/200000)⟩, ⟨347, false, (597887/1000000)⟩, ⟨257, false, (317927/1000000)⟩, ⟨79, true, (131739/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [8, 85, 103, 45, 60, 11, 92], ⟨456, true, (10639/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 86, 104, 46, 29, 10], ⟨568, true, (652/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 87, 105, 47, 104, 44], ⟨689, true, (231/1250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 0, 28, 106, 110, 104, 58], ⟨236, true, (25117/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [80, 46, 11, 30, 111, 105, 59], ⟨237, true, (119179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [80, 24, 68, 104, 59, 101], ⟨346, true, (118193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 96, 52, 30, 56, 97, 95], ⟨579, true, (108673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [72, 43, 69, 106, 108, 102, 64], ⟨368, true, (65199/500000)⟩⟩]
def state51 : List Endpoint := [⟨368, true, (65199/500000)⟩, ⟨579, true, (108673/1000000)⟩, ⟨346, true, (118193/1000000)⟩, ⟨237, true, (119179/1000000)⟩, ⟨236, true, (25117/250000)⟩, ⟨689, true, (231/1250)⟩, ⟨568, true, (652/3125)⟩, ⟨456, true, (10639/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [81, 6, 47, 106, 105, 1, 50], ⟨679, true, (6901/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [81, 10, 106, 55, 5, 49, 102], ⟨367, true, (6671/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [15, 46, 0, 4, 24, 110, 56], ⟨126, true, (225621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [16, 47, 1, 5, 81, 72], ⟨456, false, (344713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [15, 97, 4, 2, 33, 55, 64], ⟨469, true, (46633/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 98, 5, 3, 82, 15], ⟨568, false, (347079/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [81, 11, 107, 6, 9, 36, 111], ⟨267, true, (2104/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [73, 103, 51, 105, 115, 4], ⟨127, true, (38199/250000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (38199/250000)⟩, ⟨267, true, (2104/15625)⟩, ⟨568, false, (347079/1000000)⟩, ⟨469, true, (46633/200000)⟩, ⟨456, false, (344713/1000000)⟩, ⟨126, true, (225621/1000000)⟩, ⟨367, true, (6671/62500)⟩, ⟨679, true, (6901/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨127, true, (38199/250000)⟩, ⟨267, true, (2104/15625)⟩, ⟨568, false, (347079/1000000)⟩, ⟨469, true, (46633/200000)⟩, ⟨456, false, (344713/1000000)⟩, ⟨126, true, (225621/1000000)⟩, ⟨367, true, (6671/62500)⟩, ⟨679, true, (6901/62500)⟩, ⟨368, true, (65199/500000)⟩, ⟨579, true, (108673/1000000)⟩, ⟨237, true, (119179/1000000)⟩, ⟨236, true, (25117/250000)⟩, ⟨689, true, (231/1250)⟩, ⟨568, true, (652/3125)⟩, ⟨456, true, (10639/62500)⟩, ⟨56, false, (569841/1000000)⟩, ⟨179, true, (13119/100000)⟩, ⟨578, false, (91501/200000)⟩, ⟨357, false, (87367/200000)⟩, ⟨257, false, (317927/1000000)⟩, ⟨79, true, (131739/1000000)⟩, ⟨78, false, (464579/1000000)⟩, ⟨578, true, (79729/250000)⟩, ⟨567, true, (81807/500000)⟩, ⟨457, true, (4893/25000)⟩, ⟨357, true, (115777/500000)⟩, ⟨134, false, (214381/250000)⟩, ⟨123, true, (57377/500000)⟩, ⟨38, true, (178883/1000000)⟩, ⟨269, true, (41143/250000)⟩, ⟨148, true, (196879/500000)⟩, ⟨146, true, (170163/500000)⟩, ⟨358, true, (194799/1000000)⟩, ⟨78, true, (32599/100000)⟩, ⟨18, true, (23867/62500)⟩, ⟨25, true, (233461/500000)⟩, ⟨37, true, (29399/125000)⟩, ⟨157, true, (125257/1000000)⟩, ⟨467, true, (77163/500000)⟩, ⟨149, true, (187491/1000000)⟩, ⟨268, true, (54711/500000)⟩, ⟨136, true, (167479/1000000)⟩, ⟨257, true, (90633/500000)⟩, ⟨789, true, (14323/62500)⟩, ⟨379, true, (60509/500000)⟩, ⟨67, true, (13999/100000)⟩, ⟨59, true, (78111/500000)⟩, ⟨146, false, (55973/100000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 42, 43, 48, 49, 51, 52, 54, 55, 56, 57, 58, 60, 61, 67, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [47, 71, 38, 73, 49, 4], ⟨457, false, (55353/200000)⟩⟩, ⟨.polynomial 117, [37, 88, 26], ⟨35, true, (279873/500000)⟩⟩, ⟨.polynomial 68, [38, 22, 46], ⟨39, true, (487949/1000000)⟩⟩, ⟨.polynomial 69, [91, 90, 27], ⟨45, true, (9543/25000)⟩⟩, ⟨.polynomial 105, [91, 49, 27], ⟨56, true, (99151/250000)⟩⟩, ⟨.polynomial 118, [92, 38, 27], ⟨58, true, (368953/500000)⟩⟩, ⟨.polynomial 72, [88, 87, 20], ⟨245, true, (5566/15625)⟩⟩, ⟨.polynomial 73, [65, 89, 12], ⟨146, false, (278937/500000)⟩⟩]
def state53 : List Endpoint := [⟨146, false, (278937/500000)⟩, ⟨245, true, (5566/15625)⟩, ⟨58, true, (368953/500000)⟩, ⟨56, true, (99151/250000)⟩, ⟨45, true, (9543/25000)⟩, ⟨39, true, (487949/1000000)⟩, ⟨35, true, (279873/500000)⟩, ⟨457, false, (55353/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [90, 9, 46], ⟨247, true, (190991/500000)⟩⟩, ⟨.polynomial 106, [91, 38, 12], ⟨249, true, (490737/1000000)⟩⟩, ⟨.polynomial 75, [52, 10, 47], ⟨125, true, (459319/1000000)⟩⟩, ⟨.polynomial 76, [92, 51, 24], ⟨258, true, (205531/500000)⟩⟩, ⟨.polynomial 78, [13, 52, 80], ⟨278, true, (168539/500000)⟩⟩, ⟨.polynomial 107, [53, 42, 25], ⟨289, true, (229397/500000)⟩⟩, ⟨.polynomial 80, [55, 22, 84], ⟨138, true, (390877/1000000)⟩⟩, ⟨.polynomial 81, [21, 23, 83], ⟨378, true, (165067/500000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (165067/500000)⟩, ⟨138, true, (390877/1000000)⟩, ⟨289, true, (229397/500000)⟩, ⟨278, true, (168539/500000)⟩, ⟨258, true, (205531/500000)⟩, ⟨125, true, (459319/1000000)⟩, ⟨249, true, (490737/1000000)⟩, ⟨247, true, (190991/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 82, [24, 92, 28], ⟨389, true, (204099/500000)⟩⟩, ⟨.polynomial 84, [54, 40, 88], ⟨156, true, (381871/1000000)⟩⟩, ⟨.polynomial 85, [55, 40, 87], ⟨158, true, (537173/1000000)⟩⟩, ⟨.polynomial 122, [90, 35, 26], ⟨169, true, (167303/500000)⟩⟩, ⟨.polynomial 108, [89, 36, 63], ⟨189, true, (226679/500000)⟩⟩, ⟨.polynomial 109, [110, 15, 56, 49, 83], ⟨28, true, (43397/250000)⟩⟩, ⟨.polynomial 86, [16, 108, 68, 56, 81], ⟨15, true, (73179/500000)⟩⟩, ⟨.polynomial 87, [112, 11, 58, 107, 88], ⟨235, true, (3911/25000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (3911/25000)⟩, ⟨15, true, (73179/500000)⟩, ⟨28, true, (43397/250000)⟩, ⟨189, true, (226679/500000)⟩, ⟨169, true, (167303/500000)⟩, ⟨158, true, (537173/1000000)⟩, ⟨156, true, (381871/1000000)⟩, ⟨389, true, (204099/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 7, [113, 7, 21, 108, 85], ⟨239, true, (6739/40000)⟩⟩, ⟨.polynomial 8, [52, 103, 109, 104, 76], ⟨234, true, (114757/1000000)⟩⟩, ⟨.polynomial 9, [0, 57, 108, 105, 84], ⟨346, true, (59097/500000)⟩⟩, ⟨.polynomial 110, [20, 66, 110, 101, 84], ⟨145, true, (37459/250000)⟩⟩, ⟨.polynomial 88, [103, 67, 102, 58, 77], ⟨489, true, (88327/500000)⟩⟩, ⟨.polynomial 111, [27, 104, 25, 61, 89], ⟨345, true, (36057/250000)⟩⟩, ⟨.polynomial 89, [26, 102, 7, 104, 79], ⟨59, true, (80247/500000)⟩⟩, ⟨.polynomial 11, [24, 103, 20, 105, 80], ⟨259, true, (247861/1000000)⟩⟩]
def state56 : List Endpoint := [⟨259, true, (247861/1000000)⟩, ⟨59, true, (80247/500000)⟩, ⟨345, true, (36057/250000)⟩, ⟨489, true, (88327/500000)⟩, ⟨145, true, (37459/250000)⟩, ⟨346, true, (59097/500000)⟩, ⟨234, true, (114757/1000000)⟩, ⟨239, true, (6739/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [2, 104, 109, 106, 81], ⟨359, true, (206729/1000000)⟩⟩, ⟨.polynomial 90, [47, 105, 107, 15, 82], ⟨569, true, (167793/1000000)⟩⟩, ⟨.polynomial 91, [109, 106, 108, 15, 83], ⟨589, true, (191523/1000000)⟩⟩, ⟨.polynomial 92, [118, 106, 40, 108, 27], ⟨127, true, (19163/125000)⟩⟩, ⟨.polynomial 93, [31, 106, 121, 18, 38], ⟨16, true, (13037/62500)⟩⟩, ⟨.polynomial 112, [32, 105, 122, 60, 39], ⟨67, true, (15011/100000)⟩⟩, ⟨.polynomial 119, [32, 106, 123, 60, 59], ⟨568, true, (42311/200000)⟩⟩, ⟨.polynomial 20, [49, 8, 119, 37, 14, 126, 105], ⟨379, true, (7867/62500)⟩⟩]
def state57 : List Endpoint := [⟨379, true, (7867/62500)⟩, ⟨568, true, (42311/200000)⟩, ⟨67, true, (15011/100000)⟩, ⟨16, true, (13037/62500)⟩, ⟨127, true, (19163/125000)⟩, ⟨589, true, (191523/1000000)⟩, ⟨569, true, (167793/1000000)⟩, ⟨359, true, (206729/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨379, true, (7867/62500)⟩, ⟨568, true, (42311/200000)⟩, ⟨67, true, (15011/100000)⟩, ⟨16, true, (13037/62500)⟩, ⟨127, true, (19163/125000)⟩, ⟨589, true, (191523/1000000)⟩, ⟨569, true, (167793/1000000)⟩, ⟨359, true, (206729/1000000)⟩, ⟨259, true, (247861/1000000)⟩, ⟨59, true, (80247/500000)⟩, ⟨489, true, (88327/500000)⟩, ⟨145, true, (37459/250000)⟩, ⟨346, true, (59097/500000)⟩, ⟨234, true, (114757/1000000)⟩, ⟨239, true, (6739/40000)⟩, ⟨235, true, (3911/25000)⟩, ⟨15, true, (73179/500000)⟩, ⟨28, true, (43397/250000)⟩, ⟨189, true, (226679/500000)⟩, ⟨169, true, (167303/500000)⟩, ⟨378, true, (165067/500000)⟩, ⟨138, true, (390877/1000000)⟩, ⟨289, true, (229397/500000)⟩, ⟨278, true, (168539/500000)⟩, ⟨249, true, (490737/1000000)⟩, ⟨247, true, (190991/500000)⟩, ⟨146, false, (278937/500000)⟩, ⟨245, true, (5566/15625)⟩, ⟨58, true, (368953/500000)⟩, ⟨45, true, (9543/25000)⟩, ⟨35, true, (279873/500000)⟩, ⟨457, false, (55353/200000)⟩, ⟨267, true, (2104/15625)⟩, ⟨568, false, (347079/1000000)⟩, ⟨469, true, (46633/200000)⟩, ⟨456, false, (344713/1000000)⟩, ⟨126, true, (225621/1000000)⟩, ⟨367, true, (6671/62500)⟩, ⟨679, true, (6901/62500)⟩, ⟨368, true, (65199/500000)⟩, ⟨579, true, (108673/1000000)⟩, ⟨236, true, (25117/250000)⟩, ⟨56, false, (569841/1000000)⟩, ⟨578, false, (91501/200000)⟩, ⟨357, false, (87367/200000)⟩, ⟨257, false, (317927/1000000)⟩, ⟨79, true, (131739/1000000)⟩, ⟨567, true, (81807/500000)⟩, ⟨357, true, (115777/500000)⟩, ⟨134, false, (214381/250000)⟩, ⟨269, true, (41143/250000)⟩, ⟨148, true, (196879/500000)⟩, ⟨146, true, (170163/500000)⟩, ⟨78, true, (32599/100000)⟩, ⟨18, true, (23867/62500)⟩, ⟨25, true, (233461/500000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 55, 57, 58, 59, 60, 63, 65, 66, 69, 70, 71, 73, 74, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 21, [25, 9, 87, 29, 24, 94, 73], ⟨479, true, (206441/1000000)⟩⟩, ⟨.polynomial 22, [24, 10, 23, 95, 88, 29, 74], ⟨789, true, (119849/500000)⟩⟩, ⟨.polynomial 94, [78, 32, 22, 18, 23, 96, 69], ⟨137, true, (155991/1000000)⟩⟩, ⟨.polynomial 24, [43, 20, 90, 31, 11, 56, 69], ⟨257, true, (192003/1000000)⟩⟩, ⟨.polynomial 95, [82, 17, 41, 94, 1, 93, 60], ⟨136, true, (169033/1000000)⟩⟩, ⟨.polynomial 96, [56, 46, 26, 94, 90, 41, 54], ⟨268, true, (112993/1000000)⟩⟩, ⟨.polynomial 98, [17, 93, 85, 31, 87, 10, 51], ⟨149, true, (200411/1000000)⟩⟩, ⟨.polynomial 26, [38, 78, 36, 94, 102, 15, 31], ⟨57, false, (25663/125000)⟩⟩]
def state58 : List Endpoint := [⟨57, false, (25663/125000)⟩, ⟨149, true, (200411/1000000)⟩, ⟨268, true, (112993/1000000)⟩, ⟨136, true, (169033/1000000)⟩, ⟨257, true, (192003/1000000)⟩, ⟨137, true, (155991/1000000)⟩, ⟨789, true, (119849/500000)⟩, ⟨479, true, (206441/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 27, [102, 30, 61, 16, 36, 95, 79], ⟨578, true, (333737/1000000)⟩⟩, ⟨.polynomial 27, [52, 80, 103, 31, 37, 96, 62], ⟨259, false, (46639/100000)⟩⟩, ⟨.polynomial 28, [62, 97, 88, 34, 90, 60, 73], ⟨467, true, (16087/100000)⟩⟩, ⟨.polynomial 29, [91, 33, 87, 35, 62, 98, 74], ⟨478, true, (108521/500000)⟩⟩, ⟨.polynomial 113, [66, 52, 30, 106, 105, 3, 78], ⟨157, true, (130861/1000000)⟩⟩, ⟨.polynomial 33, [40, 91, 101, 93, 102, 0, 48], ⟨127, true, (313/2000)⟩⟩, ⟨.polynomial 114, [69, 89, 10, 106, 108, 8, 47], ⟨27, true, (41367/200000)⟩⟩, ⟨.polynomial 100, [45, 90, 63, 107, 109, 54, 48], ⟨37, true, (246969/1000000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (246969/1000000)⟩, ⟨27, true, (41367/200000)⟩, ⟨127, true, (313/2000)⟩, ⟨157, true, (130861/1000000)⟩, ⟨478, true, (108521/500000)⟩, ⟨467, true, (16087/100000)⟩, ⟨259, false, (46639/100000)⟩, ⟨578, true, (333737/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 115, [1, 110, 12], ⟨25, true, (245919/500000)⟩⟩, ⟨.polynomial 39, [2, 88, 104], ⟨79, false, (275747/1000000)⟩⟩, ⟨.polynomial 40, [2, 112, 66], ⟨35, true, (571523/1000000)⟩⟩, ⟨.polynomial 43, [113, 21, 66], ⟨56, true, (101681/250000)⟩⟩, ⟨.polynomial 44, [114, 87, 11], ⟨78, false, (224879/500000)⟩⟩, ⟨.polynomial 44, [115, 74, 12], ⟨58, true, (752727/1000000)⟩⟩, ⟨.polynomial 45, [25, 114, 99], ⟨18, true, (12331/31250)⟩⟩, ⟨.polynomial 46, [25, 115, 98], ⟨78, true, (33611/100000)⟩⟩]
def state60 : List Endpoint := [⟨78, true, (33611/100000)⟩, ⟨18, true, (12331/31250)⟩, ⟨58, true, (752727/1000000)⟩, ⟨78, false, (224879/500000)⟩, ⟨56, true, (101681/250000)⟩, ⟨35, true, (571523/1000000)⟩, ⟨79, false, (275747/1000000)⟩, ⟨25, true, (245919/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 103, [26, 70, 62], ⟨69, true, (78453/200000)⟩⟩, ⟨.polynomial 123, [1, 71, 23], ⟨89, true, (707547/1000000)⟩⟩, ⟨.polynomial 49, [115, 58, 15], ⟨247, true, (194263/500000)⟩⟩, ⟨.polynomial 124, [23, 13, 14], ⟨125, true, (119841/250000)⟩⟩, ⟨.polynomial 50, [116, 22, 29], ⟨258, true, (104387/250000)⟩⟩, ⟨.polynomial 51, [61, 23, 104], ⟨278, true, (340649/1000000)⟩⟩, ⟨.polynomial 53, [42, 113, 64], ⟨349, true, (444359/1000000)⟩⟩, ⟨.polynomial 120, [75, 51, 22], ⟨358, true, (56759/250000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (56759/250000)⟩, ⟨349, true, (444359/1000000)⟩, ⟨278, true, (340649/1000000)⟩, ⟨258, true, (104387/250000)⟩, ⟨125, true, (119841/250000)⟩, ⟨247, true, (194263/500000)⟩, ⟨89, true, (707547/1000000)⟩, ⟨69, true, (78453/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨358, true, (56759/250000)⟩, ⟨349, true, (444359/1000000)⟩, ⟨278, true, (340649/1000000)⟩, ⟨258, true, (104387/250000)⟩, ⟨125, true, (119841/250000)⟩, ⟨247, true, (194263/500000)⟩, ⟨89, true, (707547/1000000)⟩, ⟨69, true, (78453/200000)⟩, ⟨78, true, (33611/100000)⟩, ⟨18, true, (12331/31250)⟩, ⟨58, true, (752727/1000000)⟩, ⟨78, false, (224879/500000)⟩, ⟨56, true, (101681/250000)⟩, ⟨35, true, (571523/1000000)⟩, ⟨79, false, (275747/1000000)⟩, ⟨25, true, (245919/500000)⟩, ⟨37, true, (246969/1000000)⟩, ⟨27, true, (41367/200000)⟩, ⟨127, true, (313/2000)⟩, ⟨157, true, (130861/1000000)⟩, ⟨478, true, (108521/500000)⟩, ⟨467, true, (16087/100000)⟩, ⟨259, false, (46639/100000)⟩, ⟨57, false, (25663/125000)⟩, ⟨149, true, (200411/1000000)⟩, ⟨268, true, (112993/1000000)⟩, ⟨136, true, (169033/1000000)⟩, ⟨257, true, (192003/1000000)⟩, ⟨789, true, (119849/500000)⟩, ⟨479, true, (206441/1000000)⟩, ⟨379, true, (7867/62500)⟩, ⟨67, true, (15011/100000)⟩, ⟨589, true, (191523/1000000)⟩, ⟨569, true, (167793/1000000)⟩, ⟨359, true, (206729/1000000)⟩, ⟨259, true, (247861/1000000)⟩, ⟨59, true, (80247/500000)⟩, ⟨489, true, (88327/500000)⟩, ⟨145, true, (37459/250000)⟩, ⟨234, true, (114757/1000000)⟩, ⟨239, true, (6739/40000)⟩, ⟨235, true, (3911/25000)⟩, ⟨28, true, (43397/250000)⟩, ⟨169, true, (167303/500000)⟩, ⟨378, true, (165067/500000)⟩, ⟨146, false, (278937/500000)⟩, ⟨245, true, (5566/15625)⟩, ⟨45, true, (9543/25000)⟩, ⟨457, false, (55353/200000)⟩, ⟨267, true, (2104/15625)⟩, ⟨126, true, (225621/1000000)⟩, ⟨56, false, (569841/1000000)⟩, ⟨79, true, (131739/1000000)⟩, ⟨247, false, (293593/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (525247081/630010000)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 34, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 51, 52, 58, 59, 61, 63, 64, 68, 74, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 54, [77, 21, 75], ⟨146, true, (34687/100000)⟩⟩, ⟨.polynomial 55, [78, 21, 74], ⟨148, true, (201521/500000)⟩⟩, ⟨.polynomial 116, [9, 70], ⟨269, true, (4289/25000)⟩⟩, ⟨.polynomial 59, [47, 14], ⟨38, true, (184991/1000000)⟩⟩, ⟨.polynomial 125, [52, 57], ⟨245, false, (32483/50000)⟩⟩, ⟨.polynomial 61, [44], ⟨123, true, (114757/1000000)⟩⟩, ⟨.polynomial 62, [44], ⟨134, false, (212541/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [77, 34, 98, 24, 78, 2], ⟨247, false, (146227/250000)⟩⟩]
def state62 : List Endpoint := [⟨247, false, (146227/250000)⟩, ⟨134, false, (212541/250000)⟩, ⟨123, true, (114757/1000000)⟩, ⟨245, false, (32483/50000)⟩, ⟨38, true, (184991/1000000)⟩, ⟨269, true, (4289/25000)⟩, ⟨148, true, (201521/500000)⟩, ⟨146, true, (34687/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [76, 92, 60, 25, 21, 49, 42], ⟨357, true, (120789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [77, 93, 61, 26, 56, 55, 87], ⟨457, true, (24987/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [78, 94, 62, 27, 22, 95, 43], ⟨567, true, (85283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [79, 95, 63, 28, 21, 14, 43], ⟨578, true, (83483/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 1, 43, 103, 102, 88, 55], ⟨179, true, (13243/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [77, 1, 21, 104, 28, 55], ⟨27, true, (12939/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [78, 2, 22, 105, 78], ⟨78, false, (449563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [79, 3, 23, 106, 51, 21], ⟨79, true, (68309/500000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (68309/500000)⟩, ⟨78, false, (449563/1000000)⟩, ⟨27, true, (12939/62500)⟩, ⟨179, true, (13243/100000)⟩, ⟨578, true, (83483/250000)⟩, ⟨567, true, (85283/500000)⟩, ⟨457, true, (24987/125000)⟩, ⟨357, true, (120789/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [80, 4, 24, 107, 86, 19], ⟨257, false, (30789/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [81, 5, 25, 108, 84, 75, 99], ⟨347, false, (296809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [82, 6, 26, 109, 84, 18], ⟨357, false, (84659/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [83, 7, 27, 110, 84, 76], ⟨378, false, (430437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [84, 8, 28, 111, 84], ⟨578, false, (89477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [85, 9, 29, 112, 84, 53], ⟨789, false, (373941/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [7, 94, 111, 53, 45, 86], ⟨56, false, (556329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [8, 95, 112, 54, 37, 86], ⟨69, false, (570901/1000000)⟩⟩]
def state64 : List Endpoint := [⟨69, false, (570901/1000000)⟩, ⟨56, false, (556329/1000000)⟩, ⟨789, false, (373941/1000000)⟩, ⟨578, false, (89477/200000)⟩, ⟨378, false, (430437/1000000)⟩, ⟨357, false, (84659/200000)⟩, ⟨347, false, (296809/500000)⟩, ⟨257, false, (30789/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 96, 113, 55, 71, 14, 103], ⟨456, true, (4371/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [10, 97, 114, 56, 35, 13], ⟨568, true, (112397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, false⟩, [11, 98, 115, 57, 10, 4], ⟨679, false, (190967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [12, 99, 116, 58, 33, 55], ⟨689, true, (97977/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 0, 35, 117, 121, 116, 68], ⟨236, true, (6313/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [92, 57, 13, 37, 122, 117, 69], ⟨237, true, (60971/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, false⟩, [92, 29, 80, 116, 22, 48], ⟨267, false, (137383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [93, 30, 81, 117, 70, 114], ⟨346, true, (119051/1000000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (119051/1000000)⟩, ⟨267, false, (137383/500000)⟩, ⟨237, true, (60971/500000)⟩, ⟨236, true, (6313/62500)⟩, ⟨689, true, (97977/500000)⟩, ⟨679, false, (190967/1000000)⟩, ⟨568, true, (112397/500000)⟩, ⟨456, true, (4371/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [94, 109, 50, 37, 67, 110, 108], ⟨579, true, (109431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [25, 54, 82, 119, 121, 115, 77], ⟨368, true, (8169/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [95, 8, 59, 119, 118, 1, 62], ⟨679, true, (55887/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [95, 22, 119, 53, 6, 61, 115], ⟨367, true, (107127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 57, 0, 4, 30, 123, 54], ⟨126, true, (227661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [19, 58, 1, 5, 95, 85], ⟨456, false, (342727/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [18, 110, 4, 2, 39, 67, 75], ⟨469, true, (243539/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [19, 111, 5, 3, 96, 18], ⟨568, false, (85871/250000)⟩⟩]
def state66 : List Endpoint := [⟨568, false, (85871/250000)⟩, ⟨469, true, (243539/1000000)⟩, ⟨456, false, (342727/1000000)⟩, ⟨126, true, (227661/1000000)⟩, ⟨367, true, (107127/1000000)⟩, ⟨679, true, (55887/500000)⟩, ⟨368, true, (8169/62500)⟩, ⟨579, true, (109431/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, false, (85871/250000)⟩, ⟨469, true, (243539/1000000)⟩, ⟨456, false, (342727/1000000)⟩, ⟨126, true, (227661/1000000)⟩, ⟨367, true, (107127/1000000)⟩, ⟨679, true, (55887/500000)⟩, ⟨368, true, (8169/62500)⟩, ⟨579, true, (109431/1000000)⟩, ⟨346, true, (119051/1000000)⟩, ⟨267, false, (137383/500000)⟩, ⟨237, true, (60971/500000)⟩, ⟨236, true, (6313/62500)⟩, ⟨689, true, (97977/500000)⟩, ⟨679, false, (190967/1000000)⟩, ⟨568, true, (112397/500000)⟩, ⟨456, true, (4371/25000)⟩, ⟨69, false, (570901/1000000)⟩, ⟨56, false, (556329/1000000)⟩, ⟨578, false, (89477/200000)⟩, ⟨357, false, (84659/200000)⟩, ⟨257, false, (30789/100000)⟩, ⟨79, true, (68309/500000)⟩, ⟨78, false, (449563/1000000)⟩, ⟨27, true, (12939/62500)⟩, ⟨179, true, (13243/100000)⟩, ⟨578, true, (83483/250000)⟩, ⟨567, true, (85283/500000)⟩, ⟨457, true, (24987/125000)⟩, ⟨357, true, (120789/500000)⟩, ⟨247, false, (146227/250000)⟩, ⟨134, false, (212541/250000)⟩, ⟨123, true, (114757/1000000)⟩, ⟨38, true, (184991/1000000)⟩, ⟨269, true, (4289/25000)⟩, ⟨148, true, (201521/500000)⟩, ⟨146, true, (34687/100000)⟩, ⟨358, true, (56759/250000)⟩, ⟨278, true, (340649/1000000)⟩, ⟨125, true, (119841/250000)⟩, ⟨78, true, (33611/100000)⟩, ⟨18, true, (12331/31250)⟩, ⟨37, true, (246969/1000000)⟩, ⟨157, true, (130861/1000000)⟩, ⟨467, true, (16087/100000)⟩, ⟨259, false, (46639/100000)⟩, ⟨149, true, (200411/1000000)⟩, ⟨268, true, (112993/1000000)⟩, ⟨136, true, (169033/1000000)⟩, ⟨257, true, (192003/1000000)⟩, ⟨789, true, (119849/500000)⟩, ⟨379, true, (7867/62500)⟩, ⟨67, true, (15011/100000)⟩, ⟨59, true, (80247/500000)⟩, ⟨146, false, (278937/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨138, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 44, 48, 49, 56, 59, 61, 62, 64, 65, 66, 67, 68, 70, 71, 76, 85, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [55, 12, 78, 6, 10, 37, 82], ⟨267, true, (136793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [54, 74, 44, 76, 55, 3], ⟨457, false, (275003/1000000)⟩⟩, ⟨.polynomial 66, [25, 91, 50], ⟨25, true, (492027/1000000)⟩⟩, ⟨.polynomial 117, [44, 92, 31], ⟨35, true, (581547/1000000)⟩⟩, ⟨.polynomial 68, [45, 25, 54], ⟨39, true, (509459/1000000)⟩⟩, ⟨.polynomial 69, [95, 94, 32], ⟨45, true, (48237/125000)⟩⟩, ⟨.polynomial 105, [95, 57, 32], ⟨56, true, (103419/250000)⟩⟩, ⟨.polynomial 118, [96, 46, 32], ⟨58, true, (381521/500000)⟩⟩]
def state67 : List Endpoint := [⟨58, true, (381521/500000)⟩, ⟨56, true, (103419/250000)⟩, ⟨45, true, (48237/125000)⟩, ⟨39, true, (509459/1000000)⟩, ⟨35, true, (581547/1000000)⟩, ⟨25, true, (492027/1000000)⟩, ⟨457, false, (275003/1000000)⟩, ⟨267, true, (136793/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 126, [47, 29, 57], ⟨89, true, (356213/500000)⟩⟩, ⟨.polynomial 72, [93, 92, 24], ⟨245, true, (9021/25000)⟩⟩, ⟨.polynomial 74, [94, 9, 53], ⟨247, true, (390663/1000000)⟩⟩, ⟨.polynomial 106, [95, 44, 12], ⟨249, true, (508099/1000000)⟩⟩, ⟨.polynomial 76, [95, 58, 26], ⟨258, true, (430787/1000000)⟩⟩, ⟨.polynomial 77, [16, 59, 85], ⟨128, true, (216827/500000)⟩⟩, ⟨.polynomial 78, [13, 60, 84], ⟨278, true, (171393/500000)⟩⟩, ⟨.polynomial 107, [61, 48, 27], ⟨289, true, (480507/1000000)⟩⟩]
def state68 : List Endpoint := [⟨289, true, (480507/1000000)⟩, ⟨278, true, (171393/500000)⟩, ⟨128, true, (216827/500000)⟩, ⟨258, true, (430787/1000000)⟩, ⟨249, true, (508099/1000000)⟩, ⟨247, true, (390663/1000000)⟩, ⟨245, true, (9021/25000)⟩, ⟨89, true, (356213/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 79, [24, 94, 17], ⟨349, true, (45559/100000)⟩⟩, ⟨.polynomial 80, [64, 23, 89], ⟨138, true, (392737/1000000)⟩⟩, ⟨.polynomial 81, [22, 24, 88], ⟨378, true, (330831/1000000)⟩⟩, ⟨.polynomial 82, [25, 97, 31], ⟨389, true, (209829/500000)⟩⟩, ⟨.polynomial 84, [62, 46, 93], ⟨156, true, (394427/1000000)⟩⟩, ⟨.polynomial 85, [63, 46, 92], ⟨158, true, (557793/1000000)⟩⟩, ⟨.polynomial 122, [95, 46, 27], ⟨169, true, (84301/250000)⟩⟩, ⟨.polynomial 108, [94, 47, 72], ⟨189, true, (58141/125000)⟩⟩]
def state69 : List Endpoint := [⟨189, true, (58141/125000)⟩, ⟨169, true, (84301/250000)⟩, ⟨158, true, (557793/1000000)⟩, ⟨156, true, (394427/1000000)⟩, ⟨389, true, (209829/500000)⟩, ⟨378, true, (330831/1000000)⟩, ⟨138, true, (392737/1000000)⟩, ⟨349, true, (45559/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 109, [115, 16, 21, 56, 89], ⟨28, true, (23101/125000)⟩⟩, ⟨.polynomial 86, [17, 113, 77, 65, 87], ⟨15, true, (30643/200000)⟩⟩, ⟨.polynomial 3, [115, 17, 78, 65, 89], ⟨79, true, (8571/62500)⟩⟩, ⟨.polynomial 87, [118, 14, 24, 113, 94], ⟨235, true, (41107/250000)⟩⟩, ⟨.polynomial 7, [119, 8, 23, 114, 92], ⟨239, true, (174673/1000000)⟩⟩, ⟨.polynomial 8, [60, 109, 115, 110, 85], ⟨234, true, (57379/500000)⟩⟩, ⟨.polynomial 88, [107, 75, 106, 64, 84], ⟨489, true, (91701/500000)⟩⟩, ⟨.polynomial 111, [27, 108, 25, 67, 94], ⟨345, true, (80831/500000)⟩⟩]
def state70 : List Endpoint := [⟨345, true, (80831/500000)⟩, ⟨489, true, (91701/500000)⟩, ⟨234, true, (57379/500000)⟩, ⟨239, true, (174673/1000000)⟩, ⟨235, true, (41107/250000)⟩, ⟨79, true, (8571/62500)⟩, ⟨15, true, (30643/200000)⟩, ⟨28, true, (23101/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 89, [26, 106, 6, 108, 86], ⟨59, true, (163847/1000000)⟩⟩, ⟨.polynomial 11, [23, 107, 71, 109, 87], ⟨259, true, (63839/250000)⟩⟩, ⟨.polynomial 11, [24, 108, 72, 110, 78], ⟨145, true, (167539/1000000)⟩⟩, ⟨.polynomial 12, [3, 109, 114, 111, 89], ⟨359, true, (53007/250000)⟩⟩, ⟨.polynomial 90, [51, 110, 112, 15, 90], ⟨569, true, (43253/250000)⟩⟩, ⟨.polynomial 91, [114, 111, 113, 15, 91], ⟨589, true, (19779/100000)⟩⟩, ⟨.polynomial 93, [31, 110, 125, 17, 38], ⟨16, true, (218797/1000000)⟩⟩, ⟨.polynomial 112, [32, 109, 126, 65, 39], ⟨67, true, (79093/500000)⟩⟩]
def state71 : List Endpoint := [⟨67, true, (79093/500000)⟩, ⟨16, true, (218797/1000000)⟩, ⟨589, true, (19779/100000)⟩, ⟨569, true, (43253/250000)⟩, ⟨359, true, (53007/250000)⟩, ⟨145, true, (167539/1000000)⟩, ⟨259, true, (63839/250000)⟩, ⟨59, true, (163847/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨67, true, (79093/500000)⟩, ⟨16, true, (218797/1000000)⟩, ⟨589, true, (19779/100000)⟩, ⟨569, true, (43253/250000)⟩, ⟨359, true, (53007/250000)⟩, ⟨145, true, (167539/1000000)⟩, ⟨259, true, (63839/250000)⟩, ⟨59, true, (163847/1000000)⟩, ⟨489, true, (91701/500000)⟩, ⟨234, true, (57379/500000)⟩, ⟨239, true, (174673/1000000)⟩, ⟨235, true, (41107/250000)⟩, ⟨79, true, (8571/62500)⟩, ⟨15, true, (30643/200000)⟩, ⟨28, true, (23101/125000)⟩, ⟨189, true, (58141/125000)⟩, ⟨169, true, (84301/250000)⟩, ⟨378, true, (330831/1000000)⟩, ⟨138, true, (392737/1000000)⟩, ⟨349, true, (45559/100000)⟩, ⟨289, true, (480507/1000000)⟩, ⟨278, true, (171393/500000)⟩, ⟨128, true, (216827/500000)⟩, ⟨249, true, (508099/1000000)⟩, ⟨247, true, (390663/1000000)⟩, ⟨245, true, (9021/25000)⟩, ⟨58, true, (381521/500000)⟩, ⟨45, true, (48237/125000)⟩, ⟨35, true, (581547/1000000)⟩, ⟨25, true, (492027/1000000)⟩, ⟨457, false, (275003/1000000)⟩, ⟨267, true, (136793/1000000)⟩, ⟨568, false, (85871/250000)⟩, ⟨456, false, (342727/1000000)⟩, ⟨126, true, (227661/1000000)⟩, ⟨367, true, (107127/1000000)⟩, ⟨679, true, (55887/500000)⟩, ⟨368, true, (8169/62500)⟩, ⟨579, true, (109431/1000000)⟩, ⟨346, true, (119051/1000000)⟩, ⟨267, false, (137383/500000)⟩, ⟨237, true, (60971/500000)⟩, ⟨236, true, (6313/62500)⟩, ⟨679, false, (190967/1000000)⟩, ⟨69, false, (570901/1000000)⟩, ⟨56, false, (556329/1000000)⟩, ⟨578, false, (89477/200000)⟩, ⟨357, false, (84659/200000)⟩, ⟨257, false, (30789/100000)⟩, ⟨78, false, (449563/1000000)⟩, ⟨578, true, (83483/250000)⟩, ⟨567, true, (85283/500000)⟩, ⟨357, true, (120789/500000)⟩, ⟨247, false, (146227/250000)⟩, ⟨134, false, (212541/250000)⟩, ⟨38, true, (184991/1000000)⟩, ⟨269, true, (4289/25000)⟩, ⟨148, true, (201521/500000)⟩, ⟨146, true, (34687/100000)⟩, ⟨78, true, (33611/100000)⟩, ⟨18, true, (12331/31250)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 56, 57, 58, 59, 60, 62, 65, 66, 68, 69, 70, 72, 73, 74, 75, 79, 80, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 119, [26, 76, 92, 50, 49], ⟨568, true, (14183/62500)⟩⟩, ⟨.polynomial 20, [42, 8, 88, 29, 11, 95, 75], ⟨379, true, (130881/1000000)⟩⟩, ⟨.polynomial 21, [26, 9, 89, 29, 25, 96, 76], ⟨479, true, (213261/1000000)⟩⟩, ⟨.polynomial 127, [80, 32, 24, 16, 25, 97, 72], ⟨127, true, (158139/1000000)⟩⟩, ⟨.polynomial 22, [25, 11, 24, 98, 91, 30, 78], ⟨789, true, (124503/500000)⟩⟩, ⟨.polynomial 94, [82, 33, 22, 18, 23, 99, 74], ⟨137, true, (80603/500000)⟩⟩, ⟨.polynomial 24, [44, 20, 93, 32, 12, 65, 74], ⟨257, true, (201957/1000000)⟩⟩, ⟨.polynomial 95, [86, 16, 42, 97, 1, 96, 60], ⟨136, true, (34197/200000)⟩⟩]
def state72 : List Endpoint := [⟨136, true, (34197/200000)⟩, ⟨257, true, (201957/1000000)⟩, ⟨137, true, (80603/500000)⟩, ⟨789, true, (124503/500000)⟩, ⟨127, true, (158139/1000000)⟩, ⟨479, true, (213261/1000000)⟩, ⟨379, true, (130881/1000000)⟩, ⟨568, true, (14183/62500)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 96, [65, 50, 26, 97, 93, 42, 62], ⟨268, true, (115751/1000000)⟩⟩, ⟨.polynomial 98, [14, 96, 89, 33, 91, 5, 57], ⟨149, true, (1731/8000)⟩⟩, ⟨.polynomial 27, [104, 30, 69, 16, 36, 97, 82], ⟨578, true, (350041/1000000)⟩⟩, ⟨.polynomial 27, [105, 31, 70, 17, 37, 98, 57], ⟨29, true, (90069/200000)⟩⟩, ⟨.polynomial 27, [58, 84, 106, 32, 38, 99, 71], ⟨259, false, (84411/200000)⟩⟩, ⟨.polynomial 28, [71, 100, 92, 36, 94, 69, 78], ⟨467, true, (82931/500000)⟩⟩, ⟨.polynomial 29, [95, 34, 91, 37, 71, 101, 79], ⟨478, true, (28107/125000)⟩⟩, ⟨.polynomial 128, [111, 4, 106, 109, 70, 8, 62], ⟨28, true, (92799/500000)⟩⟩]
def state73 : List Endpoint := [⟨28, true, (92799/500000)⟩, ⟨478, true, (28107/125000)⟩, ⟨467, true, (82931/500000)⟩, ⟨259, false, (84411/200000)⟩, ⟨29, true, (90069/200000)⟩, ⟨578, true, (350041/1000000)⟩, ⟨149, true, (1731/8000)⟩, ⟨268, true, (115751/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 113, [76, 54, 31, 110, 109, 5, 84], ⟨157, true, (67879/500000)⟩⟩, ⟨.polynomial 33, [42, 96, 105, 98, 106, 0, 50], ⟨127, true, (159989/1000000)⟩⟩, ⟨.polynomial 114, [47, 94, 11, 110, 112, 9, 50], ⟨27, true, (219239/1000000)⟩⟩, ⟨.polynomial 100, [47, 95, 71, 111, 113, 56, 51], ⟨37, true, (258253/1000000)⟩⟩, ⟨.polynomial 115, [1, 114, 13], ⟨25, true, (128549/250000)⟩⟩, ⟨.polynomial 39, [2, 93, 108], ⟨79, false, (263343/1000000)⟩⟩, ⟨.polynomial 40, [2, 116, 74], ⟨35, true, (592831/1000000)⟩⟩, ⟨.polynomial 43, [117, 23, 74], ⟨56, true, (52719/125000)⟩⟩]
def state74 : List Endpoint := [⟨56, true, (52719/125000)⟩, ⟨35, true, (592831/1000000)⟩, ⟨79, false, (263343/1000000)⟩, ⟨25, true, (128549/250000)⟩, ⟨37, true, (258253/1000000)⟩, ⟨27, true, (219239/1000000)⟩, ⟨127, true, (159989/1000000)⟩, ⟨157, true, (67879/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 44, [118, 93, 13], ⟨78, false, (216727/500000)⟩⟩, ⟨.polynomial 44, [119, 84, 14], ⟨58, true, (779151/1000000)⟩⟩, ⟨.polynomial 45, [27, 118, 104], ⟨18, true, (404797/1000000)⟩⟩, ⟨.polynomial 46, [119, 2, 103], ⟨67, false, (123727/500000)⟩⟩, ⟨.polynomial 46, [28, 120, 104], ⟨78, true, (172093/500000)⟩⟩, ⟨.polynomial 103, [29, 41, 65], ⟨69, true, (50887/125000)⟩⟩, ⟨.polynomial 123, [1, 42, 25], ⟨89, true, (91291/125000)⟩⟩, ⟨.polynomial 49, [120, 62, 17], ⟨247, true, (79131/200000)⟩⟩]
def state75 : List Endpoint := [⟨247, true, (79131/200000)⟩, ⟨89, true, (91291/125000)⟩, ⟨69, true, (50887/125000)⟩, ⟨78, true, (172093/500000)⟩, ⟨67, false, (123727/500000)⟩, ⟨18, true, (404797/1000000)⟩, ⟨58, true, (779151/1000000)⟩, ⟨78, false, (216727/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨247, true, (79131/200000)⟩, ⟨89, true, (91291/125000)⟩, ⟨69, true, (50887/125000)⟩, ⟨78, true, (172093/500000)⟩, ⟨67, false, (123727/500000)⟩, ⟨18, true, (404797/1000000)⟩, ⟨58, true, (779151/1000000)⟩, ⟨78, false, (216727/500000)⟩, ⟨56, true, (52719/125000)⟩, ⟨35, true, (592831/1000000)⟩, ⟨79, false, (263343/1000000)⟩, ⟨25, true, (128549/250000)⟩, ⟨37, true, (258253/1000000)⟩, ⟨27, true, (219239/1000000)⟩, ⟨127, true, (159989/1000000)⟩, ⟨157, true, (67879/500000)⟩, ⟨28, true, (92799/500000)⟩, ⟨478, true, (28107/125000)⟩, ⟨467, true, (82931/500000)⟩, ⟨259, false, (84411/200000)⟩, ⟨29, true, (90069/200000)⟩, ⟨578, true, (350041/1000000)⟩, ⟨149, true, (1731/8000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨136, true, (34197/200000)⟩, ⟨257, true, (201957/1000000)⟩, ⟨137, true, (80603/500000)⟩, ⟨789, true, (124503/500000)⟩, ⟨479, true, (213261/1000000)⟩, ⟨379, true, (130881/1000000)⟩, ⟨568, true, (14183/62500)⟩, ⟨67, true, (79093/500000)⟩, ⟨589, true, (19779/100000)⟩, ⟨569, true, (43253/250000)⟩, ⟨359, true, (53007/250000)⟩, ⟨145, true, (167539/1000000)⟩, ⟨259, true, (63839/250000)⟩, ⟨59, true, (163847/1000000)⟩, ⟨489, true, (91701/500000)⟩, ⟨234, true, (57379/500000)⟩, ⟨239, true, (174673/1000000)⟩, ⟨235, true, (41107/250000)⟩, ⟨79, true, (8571/62500)⟩, ⟨169, true, (84301/250000)⟩, ⟨378, true, (330831/1000000)⟩, ⟨349, true, (45559/100000)⟩, ⟨245, true, (9021/25000)⟩, ⟨45, true, (48237/125000)⟩, ⟨457, false, (275003/1000000)⟩, ⟨267, true, (136793/1000000)⟩, ⟨126, true, (227661/1000000)⟩, ⟨367, true, (107127/1000000)⟩, ⟨346, true, (119051/1000000)⟩, ⟨267, false, (137383/500000)⟩, ⟨679, false, (190967/1000000)⟩, ⟨69, false, (570901/1000000)⟩, ⟨56, false, (556329/1000000)⟩, ⟨357, false, (84659/200000)⟩, ⟨357, true, (120789/500000)⟩, ⟨247, false, (146227/250000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 48, 49, 51, 57, 59, 62, 63, 66, 67, 71, 72, 75, 76, 77, 79, 84, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 124, [25, 14, 15], ⟨125, true, (62213/125000)⟩⟩, ⟨.polynomial 50, [88, 24, 31], ⟨258, true, (435679/1000000)⟩⟩, ⟨.polynomial 51, [51, 25, 77], ⟨278, true, (43193/125000)⟩⟩, ⟨.polynomial 129, [56, 89, 57], ⟨269, false, (372733/1000000)⟩⟩, ⟨.polynomial 52, [56, 55, 22], ⟨347, true, (9801/25000)⟩⟩, ⟨.polynomial 130, [63, 31, 20], ⟨135, true, (269271/500000)⟩⟩, ⟨.polynomial 120, [63, 50, 27], ⟨358, true, (257577/1000000)⟩⟩, ⟨.polynomial 54, [87, 25, 85], ⟨146, true, (175931/500000)⟩⟩]
def state76 : List Endpoint := [⟨146, true, (175931/500000)⟩, ⟨358, true, (257577/1000000)⟩, ⟨135, true, (269271/500000)⟩, ⟨347, true, (9801/25000)⟩, ⟨269, false, (372733/1000000)⟩, ⟨278, true, (43193/125000)⟩, ⟨258, true, (435679/1000000)⟩, ⟨125, true, (62213/125000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 55, [88, 25, 84], ⟨148, true, (51357/125000)⟩⟩, ⟨.polynomial 131, [24, 30, 85], ⟨158, true, (578799/1000000)⟩⟩, ⟨.polynomial 58, [30, 65], ⟨26, true, (99511/500000)⟩⟩, ⟨.polynomial 116, [13, 82], ⟨269, true, (178047/1000000)⟩⟩, ⟨.polynomial 59, [56, 19], ⟨38, true, (38131/200000)⟩⟩, ⟨.polynomial 125, [61, 72], ⟨245, false, (642167/1000000)⟩⟩, ⟨.polynomial 61, [53], ⟨123, true, (57379/500000)⟩⟩, ⟨.polynomial 62, [50], ⟨134, false, (832461/1000000)⟩⟩]
def state77 : List Endpoint := [⟨134, false, (832461/1000000)⟩, ⟨123, true, (57379/500000)⟩, ⟨245, false, (642167/1000000)⟩, ⟨38, true, (38131/200000)⟩, ⟨269, true, (178047/1000000)⟩, ⟨26, true, (99511/500000)⟩, ⟨158, true, (578799/1000000)⟩, ⟨148, true, (51357/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 132, [10], ⟨345, false, (230729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [90, 42, 110, 30, 91, 3], ⟨247, false, (290901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [89, 104, 60, 31, 27, 59, 52], ⟨357, true, (125889/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [90, 105, 61, 32, 66, 65, 100], ⟨457, true, (204139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [91, 106, 62, 33, 28, 107, 53], ⟨567, true, (88297/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [77, 0, 52, 114, 113, 100, 64], ⟨179, true, (66911/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [90, 43, 25, 115, 33, 38], ⟨27, true, (221609/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [91, 44, 26, 116, 91], ⟨57, false, (45567/250000)⟩⟩]
def state78 : List Endpoint := [⟨57, false, (45567/250000)⟩, ⟨27, true, (221609/1000000)⟩, ⟨179, true, (66911/500000)⟩, ⟨567, true, (88297/500000)⟩, ⟨457, true, (204139/1000000)⟩, ⟨357, true, (125889/500000)⟩, ⟨247, false, (290901/500000)⟩, ⟨345, false, (230729/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [92, 45, 27, 117, 61, 25], ⟨79, true, (141831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [93, 46, 28, 118, 98, 23], ⟨257, false, (37451/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [94, 47, 29, 119, 96, 19], ⟨357, false, (205989/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [95, 48, 30, 120, 96, 89], ⟨378, false, (215077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [96, 49, 31, 121, 96], ⟨578, false, (439309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [97, 50, 32, 122, 96, 61], ⟨789, false, (361639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [37, 105, 121, 61, 6, 98], ⟨56, false, (16859/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [38, 106, 122, 62, 41, 98], ⟨69, false, (556883/1000000)⟩⟩]
def state79 : List Endpoint := [⟨69, false, (556883/1000000)⟩, ⟨56, false, (16859/31250)⟩, ⟨789, false, (361639/1000000)⟩, ⟨578, false, (439309/1000000)⟩, ⟨378, false, (215077/500000)⟩, ⟨357, false, (205989/500000)⟩, ⟨257, false, (37451/125000)⟩, ⟨79, true, (141831/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [39, 107, 123, 63, 79, 12, 114], ⟨456, true, (179687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [40, 108, 124, 64, 39, 54], ⟨568, true, (121137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, false⟩, [41, 109, 125, 65, 9, 4], ⟨679, false, (7041/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [42, 110, 126, 66, 36, 62], ⟨689, true, (210121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [103, 0, 38, 127, 131, 126, 76], ⟨236, true, (20333/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [104, 64, 12, 40, 132, 127, 77], ⟨237, true, (125071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [104, 30, 88, 126, 104], ⟨126, false, (431633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [105, 31, 89, 127, 78, 124], ⟨346, true, (23941/200000)⟩⟩]
def state80 : List Endpoint := [⟨346, true, (23941/200000)⟩, ⟨126, false, (431633/1000000)⟩, ⟨237, true, (125071/1000000)⟩, ⟨236, true, (20333/200000)⟩, ⟨689, true, (210121/1000000)⟩, ⟨679, false, (7041/40000)⟩, ⟨568, true, (121137/500000)⟩, ⟨456, true, (179687/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨346, true, (23941/200000)⟩, ⟨126, false, (431633/1000000)⟩, ⟨237, true, (125071/1000000)⟩, ⟨236, true, (20333/200000)⟩, ⟨689, true, (210121/1000000)⟩, ⟨679, false, (7041/40000)⟩, ⟨568, true, (121137/500000)⟩, ⟨456, true, (179687/1000000)⟩, ⟨69, false, (556883/1000000)⟩, ⟨56, false, (16859/31250)⟩, ⟨578, false, (439309/1000000)⟩, ⟨378, false, (215077/500000)⟩, ⟨357, false, (205989/500000)⟩, ⟨257, false, (37451/125000)⟩, ⟨79, true, (141831/1000000)⟩, ⟨27, true, (221609/1000000)⟩, ⟨179, true, (66911/500000)⟩, ⟨567, true, (88297/500000)⟩, ⟨457, true, (204139/1000000)⟩, ⟨357, true, (125889/500000)⟩, ⟨247, false, (290901/500000)⟩, ⟨345, false, (230729/500000)⟩, ⟨134, false, (832461/1000000)⟩, ⟨123, true, (57379/500000)⟩, ⟨38, true, (38131/200000)⟩, ⟨269, true, (178047/1000000)⟩, ⟨26, true, (99511/500000)⟩, ⟨158, true, (578799/1000000)⟩, ⟨148, true, (51357/125000)⟩, ⟨146, true, (175931/500000)⟩, ⟨358, true, (257577/1000000)⟩, ⟨347, true, (9801/25000)⟩, ⟨269, false, (372733/1000000)⟩, ⟨278, true, (43193/125000)⟩, ⟨125, true, (62213/125000)⟩, ⟨247, true, (79131/200000)⟩, ⟨78, true, (172093/500000)⟩, ⟨67, false, (123727/500000)⟩, ⟨18, true, (404797/1000000)⟩, ⟨78, false, (216727/500000)⟩, ⟨37, true, (258253/1000000)⟩, ⟨127, true, (159989/1000000)⟩, ⟨157, true, (67879/500000)⟩, ⟨467, true, (82931/500000)⟩, ⟨259, false, (84411/200000)⟩, ⟨578, true, (350041/1000000)⟩, ⟨149, true, (1731/8000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨136, true, (34197/200000)⟩, ⟨257, true, (201957/1000000)⟩, ⟨137, true, (80603/500000)⟩, ⟨789, true, (124503/500000)⟩, ⟨479, true, (213261/1000000)⟩, ⟨379, true, (130881/1000000)⟩, ⟨67, true, (79093/500000)⟩, ⟨259, true, (63839/250000)⟩, ⟨59, true, (163847/1000000)⟩, ⟨489, true, (91701/500000)⟩, ⟨234, true, (57379/500000)⟩, ⟨378, true, (330831/1000000)⟩, ⟨349, true, (45559/100000)⟩, ⟨457, false, (275003/1000000)⟩, ⟨267, true, (136793/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 43, 44, 45, 47, 52, 54, 55, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 76, 77, 78, 79, 84, 85, 88, 89, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 83, 41, 35, 55, 84, 82], ⟨579, true, (55113/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [21, 44, 63, 92, 94, 88, 60], ⟨368, true, (16377/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [70, 8, 49, 92, 91, 1, 53], ⟨679, true, (112989/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [70, 19, 92, 44, 6, 51, 89], ⟨367, true, (21523/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [26, 33, 52, 4, 26], ⟨146, false, (541771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [27, 88, 55, 36, 27], ⟨347, false, (115651/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 49, 2, 6, 29, 98, 47], ⟨126, true, (231919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 50, 3, 7, 28, 68], ⟨456, false, (168491/500000)⟩⟩]
def state81 : List Endpoint := [⟨456, false, (168491/500000)⟩, ⟨126, true, (231919/1000000)⟩, ⟨347, false, (115651/200000)⟩, ⟨146, false, (541771/1000000)⟩, ⟨367, true, (21523/200000)⟩, ⟨679, true, (112989/1000000)⟩, ⟨368, true, (16377/125000)⟩, ⟨579, true, (55113/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [19, 86, 6, 4, 68, 60, 65], ⟨469, true, (251343/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [20, 87, 7, 5, 74, 19], ⟨568, false, (340407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [74, 14, 96, 8, 12, 43, 99], ⟨267, true, (34779/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [6, 92, 54, 94, 102, 12], ⟨267, false, (133741/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [7, 93, 55, 95, 75, 4], ⟨457, false, (269651/1000000)⟩⟩, ⟨.polynomial 66, [28, 109, 62], ⟨25, true, (258283/500000)⟩⟩, ⟨.polynomial 117, [54, 110, 33], ⟨35, true, (603031/1000000)⟩⟩, ⟨.polynomial 68, [55, 29, 68], ⟨39, true, (106193/200000)⟩⟩]
def state82 : List Endpoint := [⟨39, true, (106193/200000)⟩, ⟨35, true, (603031/1000000)⟩, ⟨25, true, (258283/500000)⟩, ⟨457, false, (269651/1000000)⟩, ⟨267, false, (133741/500000)⟩, ⟨267, true, (34779/250000)⟩, ⟨568, false, (340407/1000000)⟩, ⟨469, true, (251343/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 69, [113, 112, 34], ⟨45, true, (390139/1000000)⟩⟩, ⟨.polynomial 105, [113, 71, 34], ⟨56, true, (21389/50000)⟩⟩, ⟨.polynomial 118, [114, 54, 63], ⟨58, true, (787227/1000000)⟩⟩, ⟨.polynomial 133, [73, 33, 16], ⟨69, true, (206503/500000)⟩⟩, ⟨.polynomial 126, [56, 34, 71], ⟨89, true, (735023/1000000)⟩⟩, ⟨.polynomial 72, [112, 111, 28], ⟨245, true, (365687/1000000)⟩⟩, ⟨.polynomial 74, [113, 11, 65], ⟨247, true, (198989/500000)⟩⟩, ⟨.polynomial 106, [114, 48, 14], ⟨249, true, (52239/100000)⟩⟩]
def state83 : List Endpoint := [⟨249, true, (52239/100000)⟩, ⟨247, true, (198989/500000)⟩, ⟨245, true, (365687/1000000)⟩, ⟨89, true, (735023/1000000)⟩, ⟨69, true, (206503/500000)⟩, ⟨58, true, (787227/1000000)⟩, ⟨56, true, (21389/50000)⟩, ⟨45, true, (390139/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 76, [114, 71, 30], ⟨258, true, (18041/40000)⟩⟩, ⟨.polynomial 78, [14, 72, 103], ⟨278, true, (347867/1000000)⟩⟩, ⟨.polynomial 107, [73, 51, 30], ⟨289, true, (503919/1000000)⟩⟩, ⟨.polynomial 134, [46, 77, 69], ⟨135, true, (274371/500000)⟩⟩, ⟨.polynomial 80, [76, 26, 108], ⟨138, true, (395001/1000000)⟩⟩, ⟨.polynomial 81, [25, 27, 107], ⟨378, true, (331631/1000000)⟩⟩, ⟨.polynomial 82, [28, 116, 34], ⟨389, true, (434137/1000000)⟩⟩, ⟨.polynomial 84, [73, 48, 112], ⟨156, true, (50669/125000)⟩⟩]
def state84 : List Endpoint := [⟨156, true, (50669/125000)⟩, ⟨389, true, (434137/1000000)⟩, ⟨378, true, (331631/1000000)⟩, ⟨138, true, (395001/1000000)⟩, ⟨135, true, (274371/500000)⟩, ⟨289, true, (503919/1000000)⟩, ⟨278, true, (347867/1000000)⟩, ⟨258, true, (18041/40000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨156, true, (50669/125000)⟩, ⟨389, true, (434137/1000000)⟩, ⟨378, true, (331631/1000000)⟩, ⟨138, true, (395001/1000000)⟩, ⟨135, true, (274371/500000)⟩, ⟨289, true, (503919/1000000)⟩, ⟨278, true, (347867/1000000)⟩, ⟨258, true, (18041/40000)⟩, ⟨249, true, (52239/100000)⟩, ⟨247, true, (198989/500000)⟩, ⟨245, true, (365687/1000000)⟩, ⟨89, true, (735023/1000000)⟩, ⟨69, true, (206503/500000)⟩, ⟨58, true, (787227/1000000)⟩, ⟨56, true, (21389/50000)⟩, ⟨45, true, (390139/1000000)⟩, ⟨39, true, (106193/200000)⟩, ⟨35, true, (603031/1000000)⟩, ⟨25, true, (258283/500000)⟩, ⟨457, false, (269651/1000000)⟩, ⟨267, false, (133741/500000)⟩, ⟨267, true, (34779/250000)⟩, ⟨568, false, (340407/1000000)⟩, ⟨469, true, (251343/1000000)⟩, ⟨126, true, (231919/1000000)⟩, ⟨347, false, (115651/200000)⟩, ⟨367, true, (21523/200000)⟩, ⟨368, true, (16377/125000)⟩, ⟨579, true, (55113/500000)⟩, ⟨126, false, (431633/1000000)⟩, ⟨237, true, (125071/1000000)⟩, ⟨236, true, (20333/200000)⟩, ⟨679, false, (7041/40000)⟩, ⟨456, true, (179687/1000000)⟩, ⟨69, false, (556883/1000000)⟩, ⟨56, false, (16859/31250)⟩, ⟨578, false, (439309/1000000)⟩, ⟨357, false, (205989/500000)⟩, ⟨257, false, (37451/125000)⟩, ⟨179, true, (66911/500000)⟩, ⟨567, true, (88297/500000)⟩, ⟨357, true, (125889/500000)⟩, ⟨247, false, (290901/500000)⟩, ⟨123, true, (57379/500000)⟩, ⟨38, true, (38131/200000)⟩, ⟨269, true, (178047/1000000)⟩, ⟨26, true, (99511/500000)⟩, ⟨158, true, (578799/1000000)⟩, ⟨148, true, (51357/125000)⟩, ⟨146, true, (175931/500000)⟩, ⟨358, true, (257577/1000000)⟩, ⟨269, false, (372733/1000000)⟩, ⟨125, true, (62213/125000)⟩, ⟨78, true, (172093/500000)⟩, ⟨67, false, (123727/500000)⟩, ⟨18, true, (404797/1000000)⟩, ⟨78, false, (216727/500000)⟩, ⟨259, false, (84411/200000)⟩, ⟨578, true, (350041/1000000)⟩, ⟨149, true, (1731/8000)⟩, ⟨136, true, (34197/200000)⟩, ⟨789, true, (124503/500000)⟩, ⟨59, true, (163847/1000000)⟩, ⟨234, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 31, 33, 34, 35, 37, 39, 40, 41, 42, 44, 45, 48, 49, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 68, 69, 70, 71, 76, 77, 78, 80, 83, 88, 90, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 108, [79, 39, 61], ⟨189, true, (118957/250000)⟩⟩, ⟨.polynomial 109, [99, 14, 19, 45, 74], ⟨28, true, (195891/1000000)⟩⟩, ⟨.polynomial 86, [15, 97, 64, 57, 72], ⟨15, true, (79599/500000)⟩⟩, ⟨.polynomial 3, [99, 14, 65, 56, 74], ⟨79, true, (142329/1000000)⟩⟩, ⟨.polynomial 87, [102, 11, 22, 97, 79], ⟨235, true, (172407/1000000)⟩⟩, ⟨.polynomial 7, [103, 6, 21, 98, 77], ⟨239, true, (90719/500000)⟩⟩, ⟨.polynomial 88, [91, 65, 90, 54, 70], ⟨489, true, (190629/1000000)⟩⟩, ⟨.polynomial 111, [24, 92, 22, 57, 78], ⟨345, true, (35727/200000)⟩⟩]
def state85 : List Endpoint := [⟨345, true, (35727/200000)⟩, ⟨489, true, (190629/1000000)⟩, ⟨239, true, (90719/500000)⟩, ⟨235, true, (172407/1000000)⟩, ⟨79, true, (142329/1000000)⟩, ⟨15, true, (79599/500000)⟩, ⟨28, true, (195891/1000000)⟩, ⟨189, true, (118957/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 89, [23, 90, 5, 92, 72], ⟨59, true, (33391/200000)⟩⟩, ⟨.polynomial 11, [19, 91, 61, 93, 73], ⟨259, true, (262403/1000000)⟩⟩, ⟨.polynomial 11, [20, 92, 62, 94, 67], ⟨145, true, (23781/125000)⟩⟩, ⟨.polynomial 12, [3, 93, 15, 95, 75], ⟨359, true, (44213/200000)⟩⟩, ⟨.polynomial 90, [45, 94, 96, 12, 76], ⟨569, true, (35561/200000)⟩⟩, ⟨.polynomial 91, [98, 95, 97, 60, 77], ⟨589, true, (102087/500000)⟩⟩, ⟨.polynomial 135, [60, 92, 108, 35, 68], ⟨268, true, (127081/1000000)⟩⟩, ⟨.polynomial 93, [29, 95, 109, 15, 37], ⟨16, true, (227613/1000000)⟩⟩]
def state86 : List Endpoint := [⟨16, true, (227613/1000000)⟩, ⟨268, true, (127081/1000000)⟩, ⟨589, true, (102087/500000)⟩, ⟨569, true, (35561/200000)⟩, ⟨359, true, (44213/200000)⟩, ⟨145, true, (23781/125000)⟩, ⟨259, true, (262403/1000000)⟩, ⟨59, true, (33391/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 112, [30, 94, 110, 56, 38], ⟨67, true, (41279/250000)⟩⟩, ⟨.polynomial 136, [48, 66, 108, 77, 46], ⟨346, true, (29929/250000)⟩⟩, ⟨.polynomial 119, [31, 96, 112, 76, 74], ⟨568, true, (244007/1000000)⟩⟩, ⟨.polynomial 137, [113, 80, 30, 97, 75], ⟨689, true, (26391/125000)⟩⟩, ⟨.polynomial 20, [50, 11, 109, 37, 14, 116, 96], ⟨379, true, (27199/200000)⟩⟩, ⟨.polynomial 21, [30, 12, 110, 36, 29, 117, 97], ⟨479, true, (219289/1000000)⟩⟩, ⟨.polynomial 138, [46, 118, 103, 40, 43, 19, 57], ⟨127, true, (170079/1000000)⟩⟩, ⟨.polynomial 139, [44, 14, 112, 37, 68, 119, 99], ⟨679, true, (23063/200000)⟩⟩]
def state87 : List Endpoint := [⟨679, true, (23063/200000)⟩, ⟨127, true, (170079/1000000)⟩, ⟨479, true, (219289/1000000)⟩, ⟨379, true, (27199/200000)⟩, ⟨689, true, (26391/125000)⟩, ⟨568, true, (244007/1000000)⟩, ⟨346, true, (29929/250000)⟩, ⟨67, true, (41279/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 22, [30, 15, 29, 120, 113, 37, 100], ⟨789, true, (51639/200000)⟩⟩, ⟨.polynomial 94, [104, 42, 27, 22, 28, 121, 96], ⟨137, true, (16613/100000)⟩⟩, ⟨.polynomial 24, [54, 24, 115, 39, 16, 79, 96], ⟨257, true, (52801/250000)⟩⟩, ⟨.polynomial 140, [108, 71, 53, 82, 1, 121, 83], ⟨136, true, (3541/20000)⟩⟩, ⟨.polynomial 98, [17, 117, 110, 37, 112, 5, 66], ⟨149, true, (117691/500000)⟩⟩, ⟨.polynomial 27, [125, 34, 82, 19, 42, 118, 103], ⟨578, true, (365529/1000000)⟩⟩, ⟨.polynomial 27, [126, 35, 83, 20, 43, 119, 66], ⟨29, true, (95783/200000)⟩⟩, ⟨.polynomial 27, [67, 105, 127, 36, 44, 120, 84], ⟨259, false, (77157/200000)⟩⟩]
def state88 : List Endpoint := [⟨259, false, (77157/200000)⟩, ⟨29, true, (95783/200000)⟩, ⟨578, true, (365529/1000000)⟩, ⟨149, true, (117691/500000)⟩, ⟨136, true, (3541/20000)⟩, ⟨257, true, (52801/250000)⟩, ⟨137, true, (16613/100000)⟩, ⟨789, true, (51639/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 28, [81, 121, 113, 40, 115, 77, 100], ⟨467, true, (6801/40000)⟩⟩, ⟨.polynomial 29, [116, 38, 112, 41, 81, 122, 101], ⟨478, true, (23221/100000)⟩⟩, ⟨.polynomial 141, [32, 120, 45, 65, 3, 61, 101], ⟨36, true, (177627/1000000)⟩⟩, ⟨.polynomial 142, [127, 61, 84, 65, 126, 9, 60], ⟨126, true, (115989/500000)⟩⟩, ⟨.polynomial 128, [134, 6, 129, 132, 80, 9, 73], ⟨28, true, (201249/1000000)⟩⟩, ⟨.polynomial 113, [92, 65, 36, 133, 132, 7, 107], ⟨157, true, (70089/500000)⟩⟩, ⟨.polynomial 114, [56, 116, 11, 132, 134, 23, 60], ⟨27, true, (233547/1000000)⟩⟩, ⟨.polynomial 100, [56, 117, 80, 133, 135, 66, 61], ⟨37, true, (269329/1000000)⟩⟩]
def state89 : List Endpoint := [⟨37, true, (269329/1000000)⟩, ⟨27, true, (233547/1000000)⟩, ⟨157, true, (70089/500000)⟩, ⟨28, true, (201249/1000000)⟩, ⟨126, true, (115989/500000)⟩, ⟨36, true, (177627/1000000)⟩, ⟨478, true, (23221/100000)⟩, ⟨467, true, (6801/40000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨37, true, (269329/1000000)⟩, ⟨27, true, (233547/1000000)⟩, ⟨157, true, (70089/500000)⟩, ⟨28, true, (201249/1000000)⟩, ⟨126, true, (115989/500000)⟩, ⟨36, true, (177627/1000000)⟩, ⟨478, true, (23221/100000)⟩, ⟨467, true, (6801/40000)⟩, ⟨259, false, (77157/200000)⟩, ⟨29, true, (95783/200000)⟩, ⟨578, true, (365529/1000000)⟩, ⟨149, true, (117691/500000)⟩, ⟨136, true, (3541/20000)⟩, ⟨257, true, (52801/250000)⟩, ⟨137, true, (16613/100000)⟩, ⟨789, true, (51639/200000)⟩, ⟨679, true, (23063/200000)⟩, ⟨127, true, (170079/1000000)⟩, ⟨479, true, (219289/1000000)⟩, ⟨379, true, (27199/200000)⟩, ⟨689, true, (26391/125000)⟩, ⟨568, true, (244007/1000000)⟩, ⟨346, true, (29929/250000)⟩, ⟨67, true, (41279/250000)⟩, ⟨16, true, (227613/1000000)⟩, ⟨268, true, (127081/1000000)⟩, ⟨589, true, (102087/500000)⟩, ⟨569, true, (35561/200000)⟩, ⟨359, true, (44213/200000)⟩, ⟨145, true, (23781/125000)⟩, ⟨259, true, (262403/1000000)⟩, ⟨59, true, (33391/200000)⟩, ⟨489, true, (190629/1000000)⟩, ⟨239, true, (90719/500000)⟩, ⟨235, true, (172407/1000000)⟩, ⟨79, true, (142329/1000000)⟩, ⟨378, true, (331631/1000000)⟩, ⟨245, true, (365687/1000000)⟩, ⟨69, true, (206503/500000)⟩, ⟨45, true, (390139/1000000)⟩, ⟨457, false, (269651/1000000)⟩, ⟨267, false, (133741/500000)⟩, ⟨267, true, (34779/250000)⟩, ⟨469, true, (251343/1000000)⟩, ⟨367, true, (21523/200000)⟩, ⟨236, true, (20333/200000)⟩, ⟨679, false, (7041/40000)⟩, ⟨69, false, (556883/1000000)⟩, ⟨56, false, (16859/31250)⟩, ⟨357, false, (205989/500000)⟩, ⟨179, true, (66911/500000)⟩, ⟨567, true, (88297/500000)⟩, ⟨357, true, (125889/500000)⟩, ⟨247, false, (290901/500000)⟩, ⟨123, true, (57379/500000)⟩, ⟨269, false, (372733/1000000)⟩, ⟨234, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 42, 50, 52, 55, 59, 60, 61, 63, 66, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 91, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 143, [90, 20, 85, 38, 3, 78, 55], ⟨38, true, (205939/1000000)⟩⟩, ⟨.polynomial 115, [2, 89, 14], ⟨25, true, (537751/1000000)⟩⟩, ⟨.polynomial 39, [3, 68, 83], ⟨79, false, (49807/200000)⟩⟩, ⟨.polynomial 40, [3, 91, 55], ⟨35, true, (614107/1000000)⟩⟩, ⟨.polynomial 43, [92, 27, 55], ⟨56, true, (43471/100000)⟩⟩, ⟨.polynomial 44, [93, 68, 15], ⟨78, false, (208983/500000)⟩⟩, ⟨.polynomial 45, [30, 92, 78], ⟨18, true, (413613/1000000)⟩⟩, ⟨.polynomial 46, [93, 1, 77], ⟨67, false, (115983/500000)⟩⟩]
def state90 : List Endpoint := [⟨67, false, (115983/500000)⟩, ⟨18, true, (413613/1000000)⟩, ⟨78, false, (208983/500000)⟩, ⟨56, true, (43471/100000)⟩, ⟨35, true, (614107/1000000)⟩, ⟨79, false, (49807/200000)⟩, ⟨25, true, (537751/1000000)⟩, ⟨38, true, (205939/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 46, [31, 94, 78], ⟨78, true, (87779/250000)⟩⟩, ⟨.polynomial 103, [32, 44, 25], ⟨69, true, (10569/25000)⟩⟩, ⟨.polynomial 123, [1, 45, 25], ⟨89, true, (18791/25000)⟩⟩, ⟨.polynomial 49, [94, 53, 18], ⟨247, true, (402141/1000000)⟩⟩, ⟨.polynomial 124, [25, 29, 14], ⟨125, true, (521461/1000000)⟩⟩, ⟨.polynomial 50, [95, 38, 34], ⟨258, true, (58011/125000)⟩⟩, ⟨.polynomial 51, [56, 39, 84], ⟨278, true, (359197/1000000)⟩⟩, ⟨.polynomial 129, [56, 96, 61], ⟨269, false, (350507/1000000)⟩⟩]
def state91 : List Endpoint := [⟨269, false, (350507/1000000)⟩, ⟨278, true, (359197/1000000)⟩, ⟨258, true, (58011/125000)⟩, ⟨125, true, (521461/1000000)⟩, ⟨247, true, (402141/1000000)⟩, ⟨89, true, (18791/25000)⟩, ⟨69, true, (10569/25000)⟩, ⟨78, true, (87779/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 52, [38, 60, 23], ⟨347, true, (99339/250000)⟩⟩, ⟨.polynomial 53, [39, 95, 60], ⟨349, true, (464059/1000000)⟩⟩, ⟨.polynomial 130, [70, 32, 20], ⟨135, true, (279043/500000)⟩⟩, ⟨.polynomial 120, [68, 55, 29], ⟨358, true, (142591/500000)⟩⟩, ⟨.polynomial 54, [95, 27, 93], ⟨146, true, (14241/40000)⟩⟩, ⟨.polynomial 55, [96, 27, 92], ⟨148, true, (41821/100000)⟩⟩, ⟨.polynomial 131, [24, 32, 93], ⟨158, true, (598707/1000000)⟩⟩, ⟨.polynomial 144, [96, 73, 39], ⟨169, true, (342137/1000000)⟩⟩]
def state92 : List Endpoint := [⟨169, true, (342137/1000000)⟩, ⟨158, true, (598707/1000000)⟩, ⟨148, true, (41821/100000)⟩, ⟨146, true, (14241/40000)⟩, ⟨358, true, (142591/500000)⟩, ⟨135, true, (279043/500000)⟩, ⟨349, true, (464059/1000000)⟩, ⟨347, true, (99339/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 58, [33, 71], ⟨26, true, (218211/1000000)⟩⟩, ⟨.polynomial 116, [15, 91], ⟨269, true, (184897/1000000)⟩⟩, ⟨.polynomial 125, [66, 79], ⟨245, false, (625237/1000000)⟩⟩, ⟨.polynomial 62, [56], ⟨134, false, (101219/125000)⟩⟩, ⟨.polynomial 132, [9], ⟨345, false, (220957/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [97, 42, 117, 30, 98, 2], ⟨247, false, (14377/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [96, 111, 65, 31, 26, 64, 58], ⟨357, true, (131759/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [97, 112, 66, 32, 36, 76, 109], ⟨367, true, (6801/62500)⟩⟩]
def state93 : List Endpoint := [⟨367, true, (6801/62500)⟩, ⟨357, true, (131759/500000)⟩, ⟨247, false, (14377/25000)⟩, ⟨345, false, (220957/500000)⟩, ⟨134, false, (101219/125000)⟩, ⟨245, false, (625237/1000000)⟩, ⟨269, true, (184897/1000000)⟩, ⟨26, true, (218211/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [98, 113, 67, 33, 71, 69, 108], ⟨457, true, (5211/25000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [99, 114, 68, 34, 28, 115, 60], ⟨567, true, (91311/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [82, 0, 57, 122, 121, 108, 10], ⟨179, true, (135947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [98, 45, 26, 123, 33, 38], ⟨27, true, (236771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [99, 46, 27, 124, 99], ⟨57, false, (3197/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [100, 47, 28, 125, 68, 26], ⟨79, true, (146633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [101, 48, 29, 126, 106, 24], ⟨257, false, (145569/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [102, 49, 30, 127, 104, 19], ⟨357, false, (402119/1000000)⟩⟩]
def state94 : List Endpoint := [⟨357, false, (402119/1000000)⟩, ⟨257, false, (145569/500000)⟩, ⟨79, true, (146633/1000000)⟩, ⟨57, false, (3197/20000)⟩, ⟨27, true, (236771/1000000)⟩, ⟨179, true, (135947/1000000)⟩, ⟨567, true, (91311/500000)⟩, ⟨457, true, (5211/25000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨357, false, (402119/1000000)⟩, ⟨257, false, (145569/500000)⟩, ⟨79, true, (146633/1000000)⟩, ⟨57, false, (3197/20000)⟩, ⟨27, true, (236771/1000000)⟩, ⟨179, true, (135947/1000000)⟩, ⟨567, true, (91311/500000)⟩, ⟨457, true, (5211/25000)⟩, ⟨367, true, (6801/62500)⟩, ⟨357, true, (131759/500000)⟩, ⟨247, false, (14377/25000)⟩, ⟨345, false, (220957/500000)⟩, ⟨134, false, (101219/125000)⟩, ⟨269, true, (184897/1000000)⟩, ⟨26, true, (218211/1000000)⟩, ⟨158, true, (598707/1000000)⟩, ⟨148, true, (41821/100000)⟩, ⟨146, true, (14241/40000)⟩, ⟨349, true, (464059/1000000)⟩, ⟨347, true, (99339/250000)⟩, ⟨269, false, (350507/1000000)⟩, ⟨278, true, (359197/1000000)⟩, ⟨125, true, (521461/1000000)⟩, ⟨247, true, (402141/1000000)⟩, ⟨89, true, (18791/25000)⟩, ⟨69, true, (10569/25000)⟩, ⟨78, true, (87779/250000)⟩, ⟨67, false, (115983/500000)⟩, ⟨18, true, (413613/1000000)⟩, ⟨78, false, (208983/500000)⟩, ⟨79, false, (49807/200000)⟩, ⟨38, true, (205939/1000000)⟩, ⟨37, true, (269329/1000000)⟩, ⟨157, true, (70089/500000)⟩, ⟨126, true, (115989/500000)⟩, ⟨467, true, (6801/40000)⟩, ⟨259, false, (77157/200000)⟩, ⟨578, true, (365529/1000000)⟩, ⟨149, true, (117691/500000)⟩, ⟨136, true, (3541/20000)⟩, ⟨257, true, (52801/250000)⟩, ⟨137, true, (16613/100000)⟩, ⟨789, true, (51639/200000)⟩, ⟨679, true, (23063/200000)⟩, ⟨127, true, (170079/1000000)⟩, ⟨479, true, (219289/1000000)⟩, ⟨379, true, (27199/200000)⟩, ⟨67, true, (41279/250000)⟩, ⟨16, true, (227613/1000000)⟩, ⟨268, true, (127081/1000000)⟩, ⟨589, true, (102087/500000)⟩, ⟨259, true, (262403/1000000)⟩, ⟨59, true, (33391/200000)⟩, ⟨489, true, (190629/1000000)⟩, ⟨239, true, (90719/500000)⟩, ⟨378, true, (331631/1000000)⟩, ⟨45, true, (390139/1000000)⟩, ⟨457, false, (269651/1000000)⟩, ⟨267, true, (34779/250000)⟩, ⟨123, true, (57379/500000)⟩, ⟨234, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (411273663349/627500000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 42, 44, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 66, 70, 71, 72, 73, 76, 79, 80, 82, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 37, 26, 92, 68, 63], ⟨378, false, (53739/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [68, 38, 27, 93, 68], ⟨578, false, (432379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [69, 39, 28, 94, 68, 52], ⟨789, false, (87647/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [32, 77, 93, 50, 6, 70], ⟨56, false, (130503/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [33, 78, 94, 51, 34, 70], ⟨69, false, (16933/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [34, 79, 95, 52, 61, 12, 86], ⟨456, true, (184801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [35, 80, 96, 53, 98, 4], ⟨567, false, (27409/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [36, 81, 97, 54, 31, 49], ⟨689, true, (112347/500000)⟩⟩]
def state95 : List Endpoint := [⟨689, true, (112347/500000)⟩, ⟨567, false, (27409/125000)⟩, ⟨456, true, (184801/1000000)⟩, ⟨69, false, (16933/31250)⟩, ⟨56, false, (130503/250000)⟩, ⟨789, false, (87647/250000)⟩, ⟨578, false, (432379/1000000)⟩, ⟨378, false, (53739/125000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 0, 33, 98, 102, 97, 62], ⟨236, true, (102383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [75, 51, 11, 35, 103, 98, 63], ⟨237, true, (128427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [75, 27, 44, 97, 75], ⟨126, false, (42747/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 28, 45, 98, 71, 95], ⟨346, true, (481/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 91, 56, 35, 63, 92, 90], ⟨579, true, (55487/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [23, 48, 71, 100, 102, 96, 68], ⟨368, true, (13159/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [26, 31, 53, 2, 26], ⟨146, false, (128113/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [27, 94, 56, 34, 27], ⟨347, false, (275311/500000)⟩⟩]
def state96 : List Endpoint := [⟨347, false, (275311/500000)⟩, ⟨146, false, (128113/250000)⟩, ⟨368, true, (13159/100000)⟩, ⟨579, true, (55487/500000)⟩, ⟨346, true, (481/4000)⟩, ⟨126, false, (42747/100000)⟩, ⟨237, true, (128427/1000000)⟩, ⟨236, true, (102383/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 51, 24, 4, 75, 104, 60], ⟨126, true, (241311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 52, 25, 5, 28, 74], ⟨456, false, (316961/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [17, 92, 4, 26, 36, 63, 71], ⟨469, true, (5171/20000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [18, 93, 5, 27, 82, 17], ⟨568, false, (168443/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [82, 12, 102, 6, 10, 41, 105], ⟨267, true, (142917/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [6, 98, 56, 100, 82, 3], ⟨457, false, (255803/1000000)⟩⟩, ⟨.polynomial 66, [26, 114, 62], ⟨25, true, (21639/40000)⟩⟩, ⟨.polynomial 67, [93, 25, 108], ⟨27, false, (335949/1000000)⟩⟩]
def state97 : List Endpoint := [⟨27, false, (335949/1000000)⟩, ⟨25, true, (21639/40000)⟩, ⟨457, false, (255803/1000000)⟩, ⟨267, true, (142917/1000000)⟩, ⟨568, false, (168443/500000)⟩, ⟨469, true, (5171/20000)⟩, ⟨456, false, (316961/1000000)⟩, ⟨126, true, (241311/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 117, [56, 116, 33], ⟨35, true, (625847/1000000)⟩⟩, ⟨.polynomial 68, [57, 27, 71], ⟨39, true, (551957/1000000)⟩⟩, ⟨.polynomial 69, [119, 118, 33], ⟨45, true, (9861/25000)⟩⟩, ⟨.polynomial 105, [119, 74, 33], ⟨56, true, (220369/500000)⟩⟩, ⟨.polynomial 118, [120, 54, 65], ⟨58, true, (161929/200000)⟩⟩, ⟨.polynomial 133, [76, 31, 72], ⟨69, true, (53383/125000)⟩⟩, ⟨.polynomial 126, [56, 32, 72], ⟨89, true, (94493/125000)⟩⟩, ⟨.polynomial 72, [118, 117, 25], ⟨245, true, (370801/1000000)⟩⟩]
def state98 : List Endpoint := [⟨245, true, (370801/1000000)⟩, ⟨89, true, (94493/125000)⟩, ⟨69, true, (53383/125000)⟩, ⟨58, true, (161929/200000)⟩, ⟨56, true, (220369/500000)⟩, ⟨45, true, (9861/25000)⟩, ⟨39, true, (551957/1000000)⟩, ⟨35, true, (625847/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨245, true, (370801/1000000)⟩, ⟨89, true, (94493/125000)⟩, ⟨69, true, (53383/125000)⟩, ⟨58, true, (161929/200000)⟩, ⟨56, true, (220369/500000)⟩, ⟨45, true, (9861/25000)⟩, ⟨39, true, (551957/1000000)⟩, ⟨35, true, (625847/1000000)⟩, ⟨27, false, (335949/1000000)⟩, ⟨25, true, (21639/40000)⟩, ⟨457, false, (255803/1000000)⟩, ⟨267, true, (142917/1000000)⟩, ⟨568, false, (168443/500000)⟩, ⟨469, true, (5171/20000)⟩, ⟨126, true, (241311/1000000)⟩, ⟨347, false, (275311/500000)⟩, ⟨368, true, (13159/100000)⟩, ⟨579, true, (55487/500000)⟩, ⟨126, false, (42747/100000)⟩, ⟨237, true, (128427/1000000)⟩, ⟨236, true, (102383/1000000)⟩, ⟨689, true, (112347/500000)⟩, ⟨567, false, (27409/125000)⟩, ⟨456, true, (184801/1000000)⟩, ⟨69, false, (16933/31250)⟩, ⟨56, false, (130503/250000)⟩, ⟨789, false, (87647/250000)⟩, ⟨578, false, (432379/1000000)⟩, ⟨378, false, (53739/125000)⟩, ⟨357, false, (402119/1000000)⟩, ⟨257, false, (145569/500000)⟩, ⟨179, true, (135947/1000000)⟩, ⟨567, true, (91311/500000)⟩, ⟨367, true, (6801/62500)⟩, ⟨357, true, (131759/500000)⟩, ⟨247, false, (14377/25000)⟩, ⟨134, false, (101219/125000)⟩, ⟨269, true, (184897/1000000)⟩, ⟨26, true, (218211/1000000)⟩, ⟨158, true, (598707/1000000)⟩, ⟨148, true, (41821/100000)⟩, ⟨146, true, (14241/40000)⟩, ⟨269, false, (350507/1000000)⟩, ⟨125, true, (521461/1000000)⟩, ⟨78, true, (87779/250000)⟩, ⟨67, false, (115983/500000)⟩, ⟨18, true, (413613/1000000)⟩, ⟨78, false, (208983/500000)⟩, ⟨38, true, (205939/1000000)⟩, ⟨157, true, (70089/500000)⟩, ⟨467, true, (6801/40000)⟩, ⟨259, false, (77157/200000)⟩, ⟨578, true, (365529/1000000)⟩, ⟨149, true, (117691/500000)⟩, ⟨789, true, (51639/200000)⟩, ⟨16, true, (227613/1000000)⟩, ⟨268, true, (127081/1000000)⟩, ⟨59, true, (33391/200000)⟩, ⟨123, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (154588263/312500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 52, 54, 58, 59, 60, 61, 63, 65, 67, 68, 69, 70, 74, 80, 81, 84, 91, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 74, [82, 11, 50], ⟨247, true, (202971/500000)⟩⟩, ⟨.polynomial 106, [83, 38, 14], ⟨249, true, (536447/1000000)⟩⟩, ⟨.polynomial 78, [13, 58, 72], ⟨278, true, (181499/500000)⟩⟩, ⟨.polynomial 107, [59, 40, 24], ⟨289, true, (16771/31250)⟩⟩, ⟨.polynomial 81, [37, 20, 74], ⟨378, true, (166703/500000)⟩⟩, ⟨.polynomial 82, [21, 83, 26], ⟨389, true, (112321/250000)⟩⟩, ⟨.polynomial 84, [55, 38, 79], ⟨156, true, (2079/5000)⟩⟩, ⟨.polynomial 108, [78, 38, 61], ⟨189, true, (243571/500000)⟩⟩]
def state99 : List Endpoint := [⟨189, true, (243571/500000)⟩, ⟨156, true, (2079/5000)⟩, ⟨389, true, (112321/250000)⟩, ⟨378, true, (166703/500000)⟩, ⟨289, true, (16771/31250)⟩, ⟨278, true, (181499/500000)⟩, ⟨249, true, (536447/1000000)⟩, ⟨247, true, (202971/500000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 109, [97, 11, 17, 56, 73], ⟨28, true, (213013/1000000)⟩⟩, ⟨.polynomial 86, [12, 95, 66, 55, 71], ⟨15, true, (41173/250000)⟩⟩, ⟨.polynomial 3, [97, 11, 67, 54, 73], ⟨79, true, (147089/1000000)⟩⟩, ⟨.polynomial 7, [100, 5, 17, 95, 75], ⟨239, true, (23529/125000)⟩⟩, ⟨.polynomial 88, [89, 65, 88, 52, 71], ⟨489, true, (2483/12500)⟩⟩, ⟨.polynomial 89, [18, 87, 3, 89, 72], ⟨59, true, (42483/250000)⟩⟩, ⟨.polynomial 11, [14, 88, 57, 90, 73], ⟨259, true, (271177/1000000)⟩⟩, ⟨.polynomial 11, [15, 89, 58, 91, 66], ⟨145, true, (107547/500000)⟩⟩]
def state100 : List Endpoint := [⟨145, true, (107547/500000)⟩, ⟨259, true, (271177/1000000)⟩, ⟨59, true, (42483/250000)⟩, ⟨489, true, (2483/12500)⟩, ⟨239, true, (23529/125000)⟩, ⟨79, true, (147089/1000000)⟩, ⟨15, true, (41173/250000)⟩, ⟨28, true, (213013/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 90, [39, 90, 92, 9, 75], ⟨569, true, (36507/200000)⟩⟩, ⟨.polynomial 91, [94, 91, 93, 56, 76], ⟨589, true, (13139/62500)⟩⟩, ⟨.polynomial 145, [56, 96, 20, 38, 60], ⟨36, true, (182643/1000000)⟩⟩, ⟨.polynomial 135, [57, 89, 104, 30, 64], ⟨268, true, (144783/1000000)⟩⟩, ⟨.polynomial 146, [1, 93, 75, 53, 65], ⟨136, true, (179999/1000000)⟩⟩, ⟨.polynomial 93, [25, 93, 106, 14, 33], ⟨16, true, (236453/1000000)⟩⟩, ⟨.polynomial 112, [26, 92, 107, 54, 34], ⟨67, true, (172083/1000000)⟩⟩, ⟨.polynomial 136, [43, 64, 105, 2, 41], ⟨346, true, (124431/1000000)⟩⟩]
def state101 : List Endpoint := [⟨346, true, (124431/1000000)⟩, ⟨67, true, (172083/1000000)⟩, ⟨16, true, (236453/1000000)⟩, ⟨136, true, (179999/1000000)⟩, ⟨268, true, (144783/1000000)⟩, ⟨36, true, (182643/1000000)⟩, ⟨589, true, (13139/62500)⟩, ⟨569, true, (36507/200000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 147, [58, 97, 57, 73, 46], ⟨137, true, (18133/100000)⟩⟩, ⟨.polynomial 119, [28, 95, 110, 77, 72], ⟨568, true, (261483/1000000)⟩⟩, ⟨.polynomial 20, [45, 12, 106, 33, 14, 113, 94], ⟨379, true, (17669/125000)⟩⟩, ⟨.polynomial 21, [26, 13, 107, 32, 25, 114, 95], ⟨479, true, (112721/500000)⟩⟩, ⟨.polynomial 138, [42, 115, 101, 37, 39, 18, 53], ⟨127, true, (184459/1000000)⟩⟩, ⟨.polynomial 139, [40, 15, 109, 33, 66, 116, 97], ⟨679, true, (59761/500000)⟩⟩, ⟨.polynomial 22, [27, 16, 26, 117, 110, 33, 98], ⟨789, true, (135429/500000)⟩⟩, ⟨.polynomial 148, [57, 96, 26, 17, 25, 118, 34], ⟨379, false, (257951/1000000)⟩⟩]
def state102 : List Endpoint := [⟨379, false, (257951/1000000)⟩, ⟨789, true, (135429/500000)⟩, ⟨679, true, (59761/500000)⟩, ⟨127, true, (184459/1000000)⟩, ⟨479, true, (112721/500000)⟩, ⟨379, true, (17669/125000)⟩, ⟨568, true, (261483/1000000)⟩, ⟨137, true, (18133/100000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 24, [49, 23, 112, 35, 17, 76, 94], ⟨257, true, (55377/250000)⟩⟩, ⟨.polynomial 140, [106, 81, 66, 79, 8, 118, 80], ⟨136, true, (48463/250000)⟩⟩, ⟨.polynomial 98, [18, 114, 108, 33, 110, 5, 64], ⟨149, true, (32163/125000)⟩⟩, ⟨.polynomial 27, [62, 101, 79, 20, 38, 115, 122], ⟨289, false, (842559/1000000)⟩⟩, ⟨.polynomial 27, [123, 32, 80, 21, 39, 116, 102], ⟨578, true, (76591/200000)⟩⟩, ⟨.polynomial 27, [124, 33, 81, 22, 40, 117, 64], ⟨29, true, (509789/1000000)⟩⟩, ⟨.polynomial 27, [65, 104, 125, 34, 41, 118, 82], ⟨259, false, (176099/500000)⟩⟩, ⟨.polynomial 28, [80, 119, 112, 37, 114, 76, 99], ⟨467, true, (43519/250000)⟩⟩]
def state103 : List Endpoint := [⟨467, true, (43519/250000)⟩, ⟨259, false, (176099/500000)⟩, ⟨29, true, (509789/1000000)⟩, ⟨578, true, (76591/200000)⟩, ⟨289, false, (842559/1000000)⟩, ⟨149, true, (32163/125000)⟩, ⟨136, true, (48463/250000)⟩, ⟨257, true, (55377/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨467, true, (43519/250000)⟩, ⟨259, false, (176099/500000)⟩, ⟨29, true, (509789/1000000)⟩, ⟨578, true, (76591/200000)⟩, ⟨289, false, (842559/1000000)⟩, ⟨149, true, (32163/125000)⟩, ⟨136, true, (48463/250000)⟩, ⟨257, true, (55377/250000)⟩, ⟨379, false, (257951/1000000)⟩, ⟨789, true, (135429/500000)⟩, ⟨679, true, (59761/500000)⟩, ⟨127, true, (184459/1000000)⟩, ⟨479, true, (112721/500000)⟩, ⟨379, true, (17669/125000)⟩, ⟨568, true, (261483/1000000)⟩, ⟨137, true, (18133/100000)⟩, ⟨346, true, (124431/1000000)⟩, ⟨67, true, (172083/1000000)⟩, ⟨16, true, (236453/1000000)⟩, ⟨268, true, (144783/1000000)⟩, ⟨589, true, (13139/62500)⟩, ⟨569, true, (36507/200000)⟩, ⟨145, true, (107547/500000)⟩, ⟨259, true, (271177/1000000)⟩, ⟨59, true, (42483/250000)⟩, ⟨489, true, (2483/12500)⟩, ⟨239, true, (23529/125000)⟩, ⟨79, true, (147089/1000000)⟩, ⟨15, true, (41173/250000)⟩, ⟨28, true, (213013/1000000)⟩, ⟨189, true, (243571/500000)⟩, ⟨378, true, (166703/500000)⟩, ⟨245, true, (370801/1000000)⟩, ⟨89, true, (94493/125000)⟩, ⟨69, true, (53383/125000)⟩, ⟨45, true, (9861/25000)⟩, ⟨27, false, (335949/1000000)⟩, ⟨25, true, (21639/40000)⟩, ⟨457, false, (255803/1000000)⟩, ⟨267, true, (142917/1000000)⟩, ⟨568, false, (168443/500000)⟩, ⟨347, false, (275311/500000)⟩, ⟨368, true, (13159/100000)⟩, ⟨579, true, (55487/500000)⟩, ⟨237, true, (128427/1000000)⟩, ⟨236, true, (102383/1000000)⟩, ⟨69, false, (16933/31250)⟩, ⟨56, false, (130503/250000)⟩, ⟨789, false, (87647/250000)⟩, ⟨378, false, (53739/125000)⟩, ⟨357, false, (402119/1000000)⟩, ⟨179, true, (135947/1000000)⟩, ⟨567, true, (91311/500000)⟩, ⟨367, true, (6801/62500)⟩, ⟨247, false, (14377/25000)⟩, ⟨134, false, (101219/125000)⟩, ⟨146, true, (14241/40000)⟩, ⟨269, false, (350507/1000000)⟩, ⟨78, true, (87779/250000)⟩, ⟨18, true, (413613/1000000)⟩, ⟨38, true, (205939/1000000)⟩, ⟨123, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 40, 41, 42, 45, 48, 49, 50, 51, 52, 55, 56, 57, 59, 60, 64, 65, 66, 68, 69, 71, 72, 73, 75, 76, 81, 82, 84, 86, 88, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 141, [29, 79, 33, 45, 2, 42, 4], ⟨36, true, (48747/250000)⟩⟩, ⟨.polynomial 142, [85, 54, 57, 45, 84, 16, 42], ⟨126, true, (3919/15625)⟩⟩, ⟨.polynomial 32, [47, 7, 81, 86, 28, 58, 57], ⟨269, true, (194999/1000000)⟩⟩, ⟨.polynomial 128, [93, 6, 88, 91, 63, 10, 53], ⟨28, true, (111759/500000)⟩⟩, ⟨.polynomial 113, [63, 47, 34, 92, 91, 7, 69], ⟨157, true, (144689/1000000)⟩⟩, ⟨.polynomial 114, [42, 76, 12, 91, 93, 24, 45], ⟨27, true, (250457/1000000)⟩⟩, ⟨.polynomial 149, [87, 92, 33, 25, 8, 77, 42], ⟨689, true, (230259/1000000)⟩⟩, ⟨.polynomial 143, [97, 0, 92, 41, 3, 86, 64], ⟨38, true, (233713/1000000)⟩⟩]
def state104 : List Endpoint := [⟨38, true, (233713/1000000)⟩, ⟨689, true, (230259/1000000)⟩, ⟨27, true, (250457/1000000)⟩, ⟨157, true, (144689/1000000)⟩, ⟨28, true, (111759/500000)⟩, ⟨269, true, (194999/1000000)⟩, ⟨126, true, (3919/15625)⟩, ⟨36, true, (48747/250000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 150, [98, 17, 93, 35, 0, 89, 16], ⟨28, true, (46989/200000)⟩⟩, ⟨.polynomial 115, [3, 97, 16], ⟨25, true, (112993/200000)⟩⟩, ⟨.polynomial 39, [77, 37, 91], ⟨27, false, (335493/1000000)⟩⟩, ⟨.polynomial 39, [5, 78, 92], ⟨79, false, (1857/8000)⟩⟩, ⟨.polynomial 42, [101, 39, 24], ⟨49, true, (465531/1000000)⟩⟩, ⟨.polynomial 43, [101, 30, 65], ⟨56, true, (89541/200000)⟩⟩, ⟨.polynomial 44, [102, 80, 17], ⟨78, false, (20027/50000)⟩⟩, ⟨.polynomial 44, [103, 73, 18], ⟨58, true, (827071/1000000)⟩⟩]
def state105 : List Endpoint := [⟨58, true, (827071/1000000)⟩, ⟨78, false, (20027/50000)⟩, ⟨56, true, (89541/200000)⟩, ⟨49, true, (465531/1000000)⟩, ⟨79, false, (1857/8000)⟩, ⟨27, false, (335493/1000000)⟩, ⟨25, true, (112993/200000)⟩, ⟨28, true, (46989/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 45, [34, 102, 89], ⟨18, true, (422453/1000000)⟩⟩, ⟨.polynomial 151, [0, 2, 89], ⟨17, true, (114913/1000000)⟩⟩, ⟨.polynomial 46, [35, 104, 89], ⟨78, true, (358083/1000000)⟩⟩, ⟨.polynomial 103, [36, 46, 29], ⟨69, true, (219347/500000)⟩⟩, ⟨.polynomial 123, [1, 47, 29], ⟨89, true, (77603/100000)⟩⟩, ⟨.polynomial 152, [104, 19, 77], ⟨124, true, (699841/1000000)⟩⟩, ⟨.polynomial 49, [105, 61, 22], ⟨247, true, (409993/1000000)⟩⟩, ⟨.polynomial 50, [105, 42, 37], ⟨258, true, (249633/500000)⟩⟩]
def state106 : List Endpoint := [⟨258, true, (249633/500000)⟩, ⟨247, true, (409993/1000000)⟩, ⟨124, true, (699841/1000000)⟩, ⟨89, true, (77603/100000)⟩, ⟨69, true, (219347/500000)⟩, ⟨78, true, (358083/1000000)⟩, ⟨17, true, (114913/1000000)⟩, ⟨18, true, (422453/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨258, true, (249633/500000)⟩, ⟨247, true, (409993/1000000)⟩, ⟨124, true, (699841/1000000)⟩, ⟨89, true, (77603/100000)⟩, ⟨69, true, (219347/500000)⟩, ⟨78, true, (358083/1000000)⟩, ⟨17, true, (114913/1000000)⟩, ⟨18, true, (422453/1000000)⟩, ⟨58, true, (827071/1000000)⟩, ⟨56, true, (89541/200000)⟩, ⟨49, true, (465531/1000000)⟩, ⟨79, false, (1857/8000)⟩, ⟨27, false, (335493/1000000)⟩, ⟨25, true, (112993/200000)⟩, ⟨28, true, (46989/200000)⟩, ⟨689, true, (230259/1000000)⟩, ⟨27, true, (250457/1000000)⟩, ⟨157, true, (144689/1000000)⟩, ⟨269, true, (194999/1000000)⟩, ⟨36, true, (48747/250000)⟩, ⟨467, true, (43519/250000)⟩, ⟨259, false, (176099/500000)⟩, ⟨29, true, (509789/1000000)⟩, ⟨136, true, (48463/250000)⟩, ⟨257, true, (55377/250000)⟩, ⟨679, true, (59761/500000)⟩, ⟨127, true, (184459/1000000)⟩, ⟨479, true, (112721/500000)⟩, ⟨379, true, (17669/125000)⟩, ⟨137, true, (18133/100000)⟩, ⟨346, true, (124431/1000000)⟩, ⟨67, true, (172083/1000000)⟩, ⟨268, true, (144783/1000000)⟩, ⟨589, true, (13139/62500)⟩, ⟨569, true, (36507/200000)⟩, ⟨145, true, (107547/500000)⟩, ⟨259, true, (271177/1000000)⟩, ⟨59, true, (42483/250000)⟩, ⟨489, true, (2483/12500)⟩, ⟨239, true, (23529/125000)⟩, ⟨79, true, (147089/1000000)⟩, ⟨15, true, (41173/250000)⟩, ⟨378, true, (166703/500000)⟩, ⟨245, true, (370801/1000000)⟩, ⟨45, true, (9861/25000)⟩, ⟨457, false, (255803/1000000)⟩, ⟨267, true, (142917/1000000)⟩, ⟨236, true, (102383/1000000)⟩, ⟨69, false, (16933/31250)⟩, ⟨56, false, (130503/250000)⟩, ⟨789, false, (87647/250000)⟩, ⟨378, false, (53739/125000)⟩, ⟨179, true, (135947/1000000)⟩, ⟨367, true, (6801/62500)⟩, ⟨247, false, (14377/25000)⟩, ⟨123, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨28, false, (6550331/12550000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 30, 31, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56, 59, 62, 63, 69, 70, 71, 72, 73, 75, 77, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 51, [46, 32, 65], ⟨278, true, (3807/10000)⟩⟩, ⟨.polynomial 153, [33, 19, 16], ⟨289, true, (570041/1000000)⟩⟩, ⟨.polynomial 52, [32, 55, 22], ⟨347, true, (407323/1000000)⟩⟩, ⟨.polynomial 154, [54, 31, 53], ⟨389, false, (159787/250000)⟩⟩, ⟨.polynomial 54, [72, 24, 70], ⟨146, true, (90019/250000)⟩⟩, ⟨.polynomial 144, [71, 57, 30], ⟨169, true, (348469/1000000)⟩⟩, ⟨.polynomial 58, [28, 54], ⟨26, true, (239767/1000000)⟩⟩, ⟨.polynomial 125, [52, 61], ⟨245, false, (292113/500000)⟩⟩]
def state107 : List Endpoint := [⟨245, false, (292113/500000)⟩, ⟨26, true, (239767/1000000)⟩, ⟨169, true, (348469/1000000)⟩, ⟨146, true, (90019/250000)⟩, ⟨389, false, (159787/250000)⟩, ⟨347, true, (407323/1000000)⟩, ⟨289, true, (570041/1000000)⟩, ⟨278, true, (3807/10000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 62, [43], ⟨134, false, (392453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [72, 33, 88, 25, 73, 1], ⟨247, false, (558607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [71, 83, 50, 26, 29, 57, 81], ⟨367, true, (27969/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [72, 84, 51, 27, 55, 54, 80], ⟨457, true, (26587/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [73, 85, 52, 28, 21, 86, 46], ⟨567, true, (189271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [74, 86, 53, 29, 21, 13, 46], ⟨578, true, (76751/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 6,9, false⟩, [75, 87, 54, 30, 18, 32], ⟨679, true, (120713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [76, 88, 55, 31, 18, 13], ⟨789, true, (13553/50000)⟩⟩]
def state108 : List Endpoint := [⟨789, true, (13553/50000)⟩, ⟨679, true, (120713/1000000)⟩, ⟨578, true, (76751/200000)⟩, ⟨567, true, (189271/1000000)⟩, ⟨457, true, (26587/125000)⟩, ⟨367, true, (27969/250000)⟩, ⟨247, false, (558607/1000000)⟩, ⟨134, false, (392453/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 3, 47, 95, 94, 83, 10], ⟨179, true, (138513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [77, 3, 22, 96, 30, 31], ⟨27, true, (255739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [78, 4, 23, 97, 78], ⟨57, false, (134657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [79, 5, 24, 98, 79], ⟨78, false, (19987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [80, 6, 25, 99, 57, 23], ⟨79, true, (37941/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, true⟩, [81, 7, 26, 100, 84, 21], ⟨257, false, (281921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [82, 8, 27, 101, 82], ⟨578, false, (106353/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, true⟩, [3, 88, 100, 54, 35, 85], ⟨26, false, (357133/1000000)⟩⟩]
def state109 : List Endpoint := [⟨26, false, (357133/1000000)⟩, ⟨578, false, (106353/250000)⟩, ⟨257, false, (281921/1000000)⟩, ⟨79, true, (37941/250000)⟩, ⟨78, false, (19987/50000)⟩, ⟨57, false, (134657/1000000)⟩, ⟨27, true, (255739/1000000)⟩, ⟨179, true, (138513/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [4, 89, 101, 55, 5, 84], ⟨56, false, (124997/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,7, false⟩, [5, 90, 102, 56, 5], ⟨67, false, (10687/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 91, 103, 57, 37, 85], ⟨69, false, (65333/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 92, 104, 58, 71, 15, 97], ⟨456, true, (190977/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [8, 93, 105, 59, 38, 55, 66], ⟨469, true, (33371/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [9, 94, 106, 60, 108, 6], ⟨567, false, (205831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [10, 95, 107, 61, 33, 14], ⟨689, true, (121803/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [90, 0, 35, 108, 112, 107, 70], ⟨236, true, (1611/15625)⟩⟩]
def state110 : List Endpoint := [⟨236, true, (1611/15625)⟩, ⟨689, true, (121803/500000)⟩, ⟨567, false, (205831/1000000)⟩, ⟨469, true, (33371/125000)⟩, ⟨456, true, (190977/1000000)⟩, ⟨69, false, (65333/125000)⟩, ⟨67, false, (10687/50000)⟩, ⟨56, false, (124997/250000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨236, true, (1611/15625)⟩, ⟨689, true, (121803/500000)⟩, ⟨567, false, (205831/1000000)⟩, ⟨469, true, (33371/125000)⟩, ⟨456, true, (190977/1000000)⟩, ⟨69, false, (65333/125000)⟩, ⟨67, false, (10687/50000)⟩, ⟨56, false, (124997/250000)⟩, ⟨26, false, (357133/1000000)⟩, ⟨578, false, (106353/250000)⟩, ⟨257, false, (281921/1000000)⟩, ⟨79, true, (37941/250000)⟩, ⟨78, false, (19987/50000)⟩, ⟨27, true, (255739/1000000)⟩, ⟨179, true, (138513/1000000)⟩, ⟨789, true, (13553/50000)⟩, ⟨679, true, (120713/1000000)⟩, ⟨578, true, (76751/200000)⟩, ⟨567, true, (189271/1000000)⟩, ⟨457, true, (26587/125000)⟩, ⟨367, true, (27969/250000)⟩, ⟨247, false, (558607/1000000)⟩, ⟨134, false, (392453/500000)⟩, ⟨26, true, (239767/1000000)⟩, ⟨146, true, (90019/250000)⟩, ⟨389, false, (159787/250000)⟩, ⟨347, true, (407323/1000000)⟩, ⟨278, true, (3807/10000)⟩, ⟨247, true, (409993/1000000)⟩, ⟨124, true, (699841/1000000)⟩, ⟨78, true, (358083/1000000)⟩, ⟨17, true, (114913/1000000)⟩, ⟨18, true, (422453/1000000)⟩, ⟨157, true, (144689/1000000)⟩, ⟨269, true, (194999/1000000)⟩, ⟨467, true, (43519/250000)⟩, ⟨259, false, (176099/500000)⟩, ⟨29, true, (509789/1000000)⟩, ⟨136, true, (48463/250000)⟩, ⟨257, true, (55377/250000)⟩, ⟨127, true, (184459/1000000)⟩, ⟨137, true, (18133/100000)⟩, ⟨346, true, (124431/1000000)⟩, ⟨67, true, (172083/1000000)⟩, ⟨268, true, (144783/1000000)⟩, ⟨259, true, (271177/1000000)⟩, ⟨59, true, (42483/250000)⟩, ⟨239, true, (23529/125000)⟩, ⟨15, true, (41173/250000)⟩, ⟨378, true, (166703/500000)⟩, ⟨267, true, (142917/1000000)⟩, ⟨123, true, (57379/500000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 33, 34, 37, 38, 39, 49, 50, 52, 53, 54, 55, 56, 58, 61, 62, 63, 64, 68, 69, 71, 73, 74, 78, 87, 88, 89, 90, 91, 92, 93, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [55, 15, 11, 30, 73, 68, 47], ⟨237, true, (65953/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 62, 41, 29, 46, 63, 61], ⟨579, true, (22381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [23, 37, 52, 69, 70, 66, 51], ⟨368, true, (4157/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [25, 27, 41, 45, 25], ⟨136, false, (300399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [26, 28, 42, 46, 26], ⟨146, false, (466623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [27, 66, 46, 31, 27], ⟨347, false, (31911/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 41, 26, 48, 57, 35, 46], ⟨126, true, (129973/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [32, 8, 70, 4, 6, 34, 72], ⟨267, true, (14969/100000)⟩⟩]
def state111 : List Endpoint := [⟨267, true, (14969/100000)⟩, ⟨126, true, (129973/500000)⟩, ⟨347, false, (31911/62500)⟩, ⟨146, false, (466623/1000000)⟩, ⟨136, false, (300399/1000000)⟩, ⟨368, true, (4157/31250)⟩, ⟨579, true, (22381/200000)⟩, ⟨237, true, (65953/500000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [3, 67, 43, 69, 37, 1], ⟨127, true, (191289/1000000)⟩⟩, ⟨.polynomial 66, [22, 80, 48], ⟨25, true, (570247/1000000)⟩⟩, ⟨.polynomial 67, [67, 21, 75], ⟨27, false, (165409/500000)⟩⟩, ⟨.polynomial 69, [83, 82, 30], ⟨45, true, (49837/125000)⟩⟩, ⟨.polynomial 105, [83, 55, 30], ⟨56, true, (227177/500000)⟩⟩, ⟨.polynomial 118, [84, 43, 30], ⟨58, true, (417419/500000)⟩⟩, ⟨.polynomial 133, [57, 25, 30], ⟨69, true, (5557/12500)⟩⟩, ⟨.polynomial 155, [84, 0, 16], ⟨89, true, (390583/500000)⟩⟩]
def state112 : List Endpoint := [⟨89, true, (390583/500000)⟩, ⟨69, true, (5557/12500)⟩, ⟨58, true, (417419/500000)⟩, ⟨56, true, (227177/500000)⟩, ⟨45, true, (49837/125000)⟩, ⟨27, false, (165409/500000)⟩, ⟨25, true, (570247/1000000)⟩, ⟨127, true, (191289/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 72, [83, 82, 20], ⟨245, true, (376977/1000000)⟩⟩, ⟨.polynomial 73, [84, 10, 41], ⟨124, true, (356511/500000)⟩⟩, ⟨.polynomial 74, [85, 10, 53], ⟨247, true, (208383/500000)⟩⟩, ⟨.polynomial 106, [86, 53, 22], ⟨249, true, (554967/1000000)⟩⟩, ⟨.polynomial 75, [59, 11, 53], ⟨125, true, (278743/500000)⟩⟩, ⟨.polynomial 78, [13, 65, 79], ⟨278, true, (387473/1000000)⟩⟩, ⟨.polynomial 107, [66, 56, 23], ⟨289, true, (145847/250000)⟩⟩, ⟨.polynomial 122, [82, 37, 39], ⟨169, true, (176113/500000)⟩⟩]
def state113 : List Endpoint := [⟨169, true, (176113/500000)⟩, ⟨289, true, (145847/250000)⟩, ⟨278, true, (387473/1000000)⟩, ⟨125, true, (278743/500000)⟩, ⟨249, true, (554967/1000000)⟩, ⟨247, true, (208383/500000)⟩, ⟨124, true, (356511/500000)⟩, ⟨245, true, (376977/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨169, true, (176113/500000)⟩, ⟨289, true, (145847/250000)⟩, ⟨278, true, (387473/1000000)⟩, ⟨125, true, (278743/500000)⟩, ⟨249, true, (554967/1000000)⟩, ⟨247, true, (208383/500000)⟩, ⟨124, true, (356511/500000)⟩, ⟨245, true, (376977/1000000)⟩, ⟨89, true, (390583/500000)⟩, ⟨69, true, (5557/12500)⟩, ⟨58, true, (417419/500000)⟩, ⟨56, true, (227177/500000)⟩, ⟨45, true, (49837/125000)⟩, ⟨27, false, (165409/500000)⟩, ⟨25, true, (570247/1000000)⟩, ⟨267, true, (14969/100000)⟩, ⟨136, false, (300399/1000000)⟩, ⟨579, true, (22381/200000)⟩, ⟨236, true, (1611/15625)⟩, ⟨567, false, (205831/1000000)⟩, ⟨69, false, (65333/125000)⟩, ⟨67, false, (10687/50000)⟩, ⟨56, false, (124997/250000)⟩, ⟨26, false, (357133/1000000)⟩, ⟨578, false, (106353/250000)⟩, ⟨257, false, (281921/1000000)⟩, ⟨78, false, (19987/50000)⟩, ⟨578, true, (76751/200000)⟩, ⟨457, true, (26587/125000)⟩, ⟨134, false, (392453/500000)⟩, ⟨26, true, (239767/1000000)⟩, ⟨146, true, (90019/250000)⟩, ⟨78, true, (358083/1000000)⟩, ⟨17, true, (114913/1000000)⟩, ⟨18, true, (422453/1000000)⟩, ⟨269, true, (194999/1000000)⟩, ⟨259, false, (176099/500000)⟩, ⟨29, true, (509789/1000000)⟩, ⟨59, true, (42483/250000)⟩, ⟨15, true, (41173/250000)⟩, ⟨145, false, (153/500)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 22, 24, 26, 29, 30, 31, 32, 33, 34, 36, 41, 43, 46, 47, 48, 54, 55, 56, 58, 60, 61, 70, 72, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 93, 94, 95, 97] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 156, [39, 52, 11, 34, 43], ⟨16, true, (14779/62500)⟩⟩, ⟨.polynomial 86, [11, 54, 39, 35, 43], ⟨15, true, (42621/250000)⟩⟩, ⟨.polynomial 3, [56, 10, 40, 34, 45], ⟨79, true, (152309/1000000)⟩⟩, ⟨.polynomial 157, [58, 38, 40, 21, 26], ⟨239, true, (98977/500000)⟩⟩, ⟨.polynomial 89, [16, 51, 2, 53, 44], ⟨59, true, (86493/500000)⟩⟩, ⟨.polynomial 11, [12, 52, 8, 54, 45], ⟨259, true, (284003/1000000)⟩⟩, ⟨.polynomial 11, [13, 53, 9, 55, 42], ⟨145, true, (987/4000)⟩⟩, ⟨.polynomial 158, [37, 53, 6, 22, 28], ⟨126, true, (269929/1000000)⟩⟩]
def state114 : List Endpoint := [⟨126, true, (269929/1000000)⟩, ⟨145, true, (987/4000)⟩, ⟨259, true, (284003/1000000)⟩, ⟨59, true, (86493/500000)⟩, ⟨239, true, (98977/500000)⟩, ⟨79, true, (152309/1000000)⟩, ⟨15, true, (42621/250000)⟩, ⟨16, true, (14779/62500)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 159, [26, 8, 0, 58, 24], ⟨269, true, (204459/1000000)⟩⟩, ⟨.polynomial 160, [41, 60, 6, 11, 22], ⟨789, true, (279057/1000000)⟩⟩, ⟨.polynomial 161, [64, 0, 42, 27, 34], ⟨79, true, (155199/1000000)⟩⟩, ⟨.polynomial 162, [16, 28, 62, 39, 36], ⟨479, true, (117797/500000)⟩⟩, ⟨.polynomial 119, [22, 57, 64, 39, 38], ⟨568, true, (283507/1000000)⟩⟩, ⟨.polynomial 163, [22, 64, 2, 4, 57], ⟨679, true, (1587/12500)⟩⟩, ⟨.polynomial 138, [6, 68, 60, 28, 29, 12, 36], ⟨127, true, (207317/1000000)⟩⟩, ⟨.polynomial 164, [61, 10, 1, 13, 15, 69, 37], ⟨179, true, (70491/500000)⟩⟩]
def state115 : List Endpoint := [⟨179, true, (70491/500000)⟩, ⟨127, true, (207317/1000000)⟩, ⟨679, true, (1587/12500)⟩, ⟨568, true, (283507/1000000)⟩, ⟨479, true, (117797/500000)⟩, ⟨79, true, (155199/1000000)⟩, ⟨789, true, (279057/1000000)⟩, ⟨269, true, (204459/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨179, true, (70491/500000)⟩, ⟨127, true, (207317/1000000)⟩, ⟨568, true, (283507/1000000)⟩, ⟨479, true, (117797/500000)⟩, ⟨269, true, (204459/1000000)⟩, ⟨145, true, (987/4000)⟩, ⟨259, true, (284003/1000000)⟩, ⟨239, true, (98977/500000)⟩, ⟨289, true, (145847/250000)⟩, ⟨249, true, (554967/1000000)⟩, ⟨247, true, (208383/500000)⟩, ⟨124, true, (356511/500000)⟩, ⟨58, true, (417419/500000)⟩, ⟨236, true, (1611/15625)⟩, ⟨567, false, (205831/1000000)⟩, ⟨69, false, (65333/125000)⟩, ⟨578, false, (106353/250000)⟩, ⟨257, false, (281921/1000000)⟩, ⟨134, false, (392453/500000)⟩, ⟨26, true, (239767/1000000)⟩, ⟨146, true, (90019/250000)⟩, ⟨78, true, (358083/1000000)⟩, ⟨17, true, (114913/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 3, 4, 7, 9, 10, 12, 17, 20, 21, 22, 26, 34, 35, 36, 40, 41, 45, 46, 47, 48, 49, 57, 60, 61, 62, 63, 64, 65, 66, 67, 70] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.polynomial 98, [5, 31, 27, 10, 29, 1, 17], ⟨149, true, (28727/100000)⟩⟩, ⟨.polynomial 27, [17, 25, 22, 7, 13, 32, 33], ⟨289, false, (704547/1000000)⟩⟩, ⟨.polynomial 27, [34, 10, 23, 8, 14, 33, 26], ⟨578, true, (81167/200000)⟩⟩, ⟨.polynomial 27, [35, 11, 24, 9, 15, 34, 19], ⟨29, true, (109819/200000)⟩⟩, ⟨.polynomial 28, [24, 35, 30, 13, 32, 8, 27], ⟨467, true, (45221/250000)⟩⟩, ⟨.polynomial 165, [19, 3, 30, 11, 7, 36, 2], ⟨269, false, (227283/1000000)⟩⟩, ⟨.polynomial 32, [19, 5, 36, 17, 13, 26, 24], ⟨269, true, (213029/1000000)⟩⟩, ⟨.polynomial 166, [20, 10, 37, 17, 14, 2, 1], ⟨347, true, (434949/1000000)⟩⟩]
def state116 : List Endpoint := [⟨347, true, (434949/1000000)⟩, ⟨269, true, (213029/1000000)⟩, ⟨269, false, (227283/1000000)⟩, ⟨467, true, (45221/250000)⟩, ⟨29, true, (109819/200000)⟩, ⟨578, true, (81167/200000)⟩, ⟨289, false, (704547/1000000)⟩, ⟨149, true, (28727/100000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 167, [27, 8, 1, 30, 4, 34, 23], ⟨127, true, (209213/1000000)⟩⟩, ⟨.polynomial 168, [22, 9, 39, 0, 16, 35, 3], ⟨137, true, (230559/1000000)⟩⟩, ⟨.polynomial 169, [2, 0, 38], ⟨134, true, (189627/250000)⟩⟩, ⟨.polynomial 62, [16], ⟨134, false, (3013/4000)⟩⟩]
def state117 : List Endpoint := [⟨134, false, (3013/4000)⟩, ⟨134, true, (189627/250000)⟩, ⟨137, true, (230559/1000000)⟩, ⟨127, true, (209213/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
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
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 1) (u := 0) (low := (189627/250000)) (high := (3013/4000))
    hstate117 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmpmm
