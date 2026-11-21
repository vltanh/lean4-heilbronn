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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpmmpp

/-! The scalar contradiction of the CR/SH route Rppmmmpmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmppm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,9) true, Bracket.fact (6,2,5) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((33575503991/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-95235492483/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2766569201157/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((9231453009/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((40788319/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-851445452943/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((2093730047/156875000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((4045393917/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4722131318763/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((10241/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1557794127/100400000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-125675504997/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht12 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨145, false, (92793/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1631806073/1968781250)⟩, ⟨12, false, (17537877/50200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3233851353099/10040000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3460145153099/10040000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨34, true, (3460145153099/10040000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,5,1) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26438663729/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26438663729/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (95269737963/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((95269737963/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1631806073/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1631806073/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (17537877/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((17537877/50200000))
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
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3233851353099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3233851353099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3460145153099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3460145153099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3460145153099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3460145153099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 4 2 5 8 9
def clause : Clause := [[(1,[258, 349]), (-1,[589, 234]), (-1,[289, 345]), (-1,[259, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(1,[16, 358]), (-1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 5 8 9
def clause : Clause := [[(1,[258, 369]), (-1,[589, 236]), (-1,[289, 356]), (-1,[259, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 3 4 5 6
def clause : Clause := [[(-1,[345, 167]), (1,[456, 137]), (-1,[356, 147]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 3 4 5 6
def clause : Clause := [[(-1,[345, 168]), (1,[456, 138]), (-1,[356, 148]), (-1,[346, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 5 7 9
def clause : Clause := [[(-1,[57, 689]), (-1,[579, 68]), (1,[79, 568]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 2 3 7 9
def clause : Clause := [[(1,[237, 689]), (-1,[379, 268]), (-1,[279, 368]), (-1,[239, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 2 4 5 7
def clause : Clause := [[(-1,[245, 678]), (-1,[457, 268]), (-1,[257, 468]), (1,[247, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (8,3,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 3 0 7 8 9
def clause : Clause := [[(-1,[78, 239]), (-1,[789, 23]), (1,[89, 237]), (-1,[79, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(1,[267, 358]), (-1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (-1,[167, 345]), (1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 6 0 5 7 9
def clause : Clause := [[(-1,[57, 169]), (-1,[579, 16]), (1,[79, 156]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 3 4 5 6
def clause : Clause := [[(-1,[345, 678]), (1,[456, 378]), (-1,[356, 478]), (-1,[346, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(1,[378]), (-1,[389]), (-1,[379]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨3,5,7,8,9⟩
def clause : Clause := [[(1,[357, 389]), (-1,[358, 379]), (-1,[359, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(1,[67, 689]), (-1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 6 2 4 5 7
def clause : Clause := [[(-1,[245, 167]), (-1,[457, 126]), (-1,[257, 146]), (1,[247, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 54, 51], ⟨456, false, (55593/200000)⟩⟩, ⟨.polynomial 1, [6, 52, 49], ⟨568, false, (55593/200000)⟩⟩, ⟨.polynomial 2, [6, 50, 32], ⟨136, false, (93873/200000)⟩⟩, ⟨.polynomial 3, [86, 76, 84, 80, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [87, 60, 82, 71, 26], ⟨235, true, (105871/500000)⟩⟩, ⟨.polynomial 5, [84, 56, 83, 59, 14], ⟨36, true, (176527/1000000)⟩⟩, ⟨.polynomial 6, [73, 57, 1, 60, 15], ⟨236, true, (98367/1000000)⟩⟩, ⟨.polynomial 7, [62, 58, 61, 59, 16], ⟨136, true, (49311/200000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (49311/200000)⟩, ⟨236, true, (98367/1000000)⟩, ⟨36, true, (176527/1000000)⟩, ⟨235, true, (105871/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨136, false, (93873/200000)⟩, ⟨568, false, (55593/200000)⟩, ⟨456, false, (55593/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 52, 72, 64, 16], ⟨245, true, (10497/50000)⟩⟩, ⟨.polynomial 9, [82, 50, 81, 51, 27], ⟨589, true, (111679/1000000)⟩⟩, ⟨.polynomial 10, [66, 43, 62, 51, 11], ⟨359, true, (16337/100000)⟩⟩, ⟨.polynomial 11, [65, 47, 62, 51, 8], ⟨456, true, (55281/500000)⟩⟩, ⟨.polynomial 12, [8, 62, 85, 78, 23], ⟨38, true, (113071/1000000)⟩⟩, ⟨.polynomial 13, [86, 43, 83, 47, 11], ⟨18, true, (8499/25000)⟩⟩, ⟨.polynomial 13, [87, 44, 84, 48, 29], ⟨568, true, (15687/125000)⟩⟩, ⟨.polynomial 14, [29, 13, 85, 5, 88], ⟨689, false, (336093/1000000)⟩⟩]
def state1 : List Endpoint := [⟨689, false, (336093/1000000)⟩, ⟨568, true, (15687/125000)⟩, ⟨18, true, (8499/25000)⟩, ⟨38, true, (113071/1000000)⟩, ⟨456, true, (55281/500000)⟩, ⟨359, true, (16337/100000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨245, true, (10497/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [86, 42, 84, 46, 31], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 16, [88, 7, 85, 50, 17], ⟨59, true, (108591/1000000)⟩⟩, ⟨.polynomial 17, [65, 0, 63, 92, 64, 91, 39], ⟨789, true, (27561/200000)⟩⟩, ⟨.polynomial 18, [51, 6, 65, 92, 8, 88, 33], ⟨357, true, (34409/250000)⟩⟩, ⟨.polynomial 19, [10, 87, 77, 76, 80, 73, 31], ⟨349, true, (75929/250000)⟩⟩, ⟨.polynomial 20, [51, 99, 91, 73, 7, 72, 26], ⟨16, true, (56607/200000)⟩⟩, ⟨.polynomial 21, [47, 100, 91, 73, 92, 2, 27], ⟨67, true, (190959/1000000)⟩⟩, ⟨.polynomial 22, [62, 73, 51, 79, 61, 3, 29], ⟨478, true, (103017/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (103017/1000000)⟩, ⟨67, true, (190959/1000000)⟩, ⟨16, true, (56607/200000)⟩, ⟨349, true, (75929/250000)⟩, ⟨357, true, (34409/250000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [49, 80, 0, 75, 61, 4, 29], ⟨467, true, (52081/500000)⟩⟩, ⟨.polynomial 24, [15, 18, 82, 76, 85, 73, 36], ⟨369, true, (61459/500000)⟩⟩, ⟨.polynomial 25, [65, 71, 54, 5, 64, 72, 29], ⟨478, true, (7259/62500)⟩⟩, ⟨.polynomial 26, [108, 64, 100, 90, 23, 15, 38], ⟨46, true, (123437/1000000)⟩⟩, ⟨.polynomial 27, [84, 59, 79, 67, 82, 63, 27], ⟨137, true, (155577/1000000)⟩⟩, ⟨.polynomial 28, [85, 59, 80, 67, 83, 63, 33], ⟨456, true, (12489/100000)⟩⟩, ⟨.polynomial 29, [103, 54, 20, 7, 12, 55, 44], ⟨567, true, (109489/1000000)⟩⟩, ⟨.polynomial 30, [112, 56, 92, 101, 105, 90, 29], ⟨27, true, (155577/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (155577/1000000)⟩, ⟨567, true, (109489/1000000)⟩, ⟨456, true, (12489/100000)⟩, ⟨137, true, (155577/1000000)⟩, ⟨46, true, (123437/1000000)⟩, ⟨478, true, (7259/62500)⟩, ⟨369, true, (61459/500000)⟩, ⟨467, true, (52081/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [110, 57, 12, 102, 106, 80, 30], ⟨37, true, (64127/250000)⟩⟩, ⟨.polynomial 32, [107, 16, 65, 103, 15, 58, 31], ⟨79, true, (53827/500000)⟩⟩, ⟨.polynomial 33, [80, 93, 92, 82, 99, 59, 18], ⟨237, true, (128669/1000000)⟩⟩, ⟨.polynomial 34, [26, 60, 78, 94, 96, 72, 33], ⟨247, true, (132471/1000000)⟩⟩, ⟨.polynomial 35, [4, 110, 97], ⟨25, true, (341577/1000000)⟩⟩, ⟨.polynomial 36, [111, 14, 6], ⟨56, true, (49181/125000)⟩⟩, ⟨.polynomial 37, [16, 108, 68], ⟨18, true, (93807/200000)⟩⟩, ⟨.polynomial 38, [16, 109, 64], ⟨78, true, (376959/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (376959/1000000)⟩, ⟨18, true, (93807/200000)⟩, ⟨56, true, (49181/125000)⟩, ⟨25, true, (341577/1000000)⟩, ⟨247, true, (132471/1000000)⟩, ⟨237, true, (128669/1000000)⟩, ⟨79, true, (53827/500000)⟩, ⟨37, true, (64127/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (376959/1000000)⟩, ⟨18, true, (93807/200000)⟩, ⟨56, true, (49181/125000)⟩, ⟨25, true, (341577/1000000)⟩, ⟨247, true, (132471/1000000)⟩, ⟨237, true, (128669/1000000)⟩, ⟨79, true, (53827/500000)⟩, ⟨37, true, (64127/250000)⟩, ⟨27, true, (155577/1000000)⟩, ⟨456, true, (12489/100000)⟩, ⟨137, true, (155577/1000000)⟩, ⟨46, true, (123437/1000000)⟩, ⟨478, true, (7259/62500)⟩, ⟨369, true, (61459/500000)⟩, ⟨467, true, (52081/500000)⟩, ⟨67, true, (190959/1000000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨568, true, (15687/125000)⟩, ⟨359, true, (16337/100000)⟩, ⟨589, true, (111679/1000000)⟩, ⟨136, true, (49311/200000)⟩, ⟨236, true, (98367/1000000)⟩, ⟨36, true, (176527/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨456, false, (55593/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1631806073/1968781250)⟩, ⟨12, false, (17537877/50200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3460145153099/10040000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 21, 22, 25, 29, 30, 32, 33, 34, 36, 39, 42, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 75, 77, 79, 81, 82, 84, 86, 88, 89, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 111, 113, 114, 115, 116, 118, 120, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [15, 6, 44], ⟨69, true, (391613/1000000)⟩⟩, ⟨.polynomial 40, [23, 72, 64], ⟨234, true, (284367/1000000)⟩⟩, ⟨.polynomial 41, [7, 68, 60], ⟨239, true, (314669/1000000)⟩⟩, ⟨.polynomial 42, [66, 64, 12], ⟨345, true, (31089/100000)⟩⟩, ⟨.polynomial 43, [33, 67, 25], ⟨146, false, (26847/50000)⟩⟩, ⟨.polynomial 44, [68, 65, 19], ⟨347, true, (145081/500000)⟩⟩, ⟨.polynomial 45, [67, 65, 24], ⟨358, true, (38937/125000)⟩⟩, ⟨.polynomial 46, [28, 66, 56], ⟨138, true, (86511/200000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (86511/200000)⟩, ⟨358, true, (38937/125000)⟩, ⟨347, true, (145081/500000)⟩, ⟨146, false, (26847/50000)⟩, ⟨345, true, (31089/100000)⟩, ⟨239, true, (314669/1000000)⟩, ⟨234, true, (284367/1000000)⟩, ⟨69, true, (391613/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [18, 66, 54], ⟨139, true, (341577/1000000)⟩⟩, ⟨.polynomial 48, [63, 23, 59], ⟨146, true, (145081/500000)⟩⟩, ⟨.polynomial 49, [64, 22, 57], ⟨148, true, (4721/15625)⟩⟩, ⟨.polynomial 50, [3, 47], ⟨38, true, (114169/1000000)⟩⟩, ⟨.polynomial 51, [20, 55], ⟨127, true, (51223/500000)⟩⟩, ⟨.polynomial 52, [7, 43], ⟨357, true, (158563/1000000)⟩⟩, ⟨.polynomial 53, [62, 9], ⟨149, true, (132561/1000000)⟩⟩, ⟨.polynomial 54, [13], ⟨123, true, (284367/1000000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (284367/1000000)⟩, ⟨149, true, (132561/1000000)⟩, ⟨357, true, (158563/1000000)⟩, ⟨127, true, (51223/500000)⟩, ⟨38, true, (114169/1000000)⟩, ⟨148, true, (4721/15625)⟩, ⟨146, true, (145081/500000)⟩, ⟨139, true, (341577/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [80], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 56, [13], ⟨135, false, (68911/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [60, 81, 29, 41, 35, 37, 73], ⟨569, true, (105229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 5, 97, 26, 95, 10, 70], ⟨179, true, (191/1600)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 78, 26, 27, 100, 16, 75], ⟨457, true, (141557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [60, 79, 27, 28, 23, 82, 2], ⟨567, true, (32507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [61, 80, 28, 29, 99, 15, 42], ⟨578, true, (25229/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 76, 98, 34, 107, 21, 96], ⟨236, true, (23327/200000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (23327/200000)⟩, ⟨578, true, (25229/125000)⟩, ⟨567, true, (32507/250000)⟩, ⟨457, true, (141557/1000000)⟩, ⟨179, true, (191/1600)⟩, ⟨569, true, (105229/1000000)⟩, ⟨135, false, (68911/100000)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [61, 1, 24, 102, 27, 48], ⟨27, true, (78929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [62, 2, 25, 103, 62], ⟨78, false, (581663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [63, 3, 26, 104, 43, 100], ⟨79, true, (60169/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 4, 27, 105, 67, 54], ⟨378, false, (420481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [2, 73, 103, 43, 108, 7, 84], ⟨456, true, (65251/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 74, 104, 44, 106, 6], ⟨568, true, (143231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 75, 105, 45, 104, 46], ⟨689, true, (66497/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 0, 30, 106, 68, 48], ⟨56, false, (638979/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (638979/1000000)⟩, ⟨689, true, (66497/500000)⟩, ⟨568, true, (143231/1000000)⟩, ⟨456, true, (65251/500000)⟩, ⟨378, false, (420481/1000000)⟩, ⟨79, true, (60169/500000)⟩, ⟨78, false, (581663/1000000)⟩, ⟨27, true, (78929/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, false, (638979/1000000)⟩, ⟨689, true, (66497/500000)⟩, ⟨568, true, (143231/1000000)⟩, ⟨456, true, (65251/500000)⟩, ⟨378, false, (420481/1000000)⟩, ⟨79, true, (60169/500000)⟩, ⟨27, true, (78929/500000)⟩, ⟨236, true, (23327/200000)⟩, ⟨578, true, (25229/125000)⟩, ⟨567, true, (32507/250000)⟩, ⟨457, true, (141557/1000000)⟩, ⟨179, true, (191/1600)⟩, ⟨135, false, (68911/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (284367/1000000)⟩, ⟨149, true, (132561/1000000)⟩, ⟨127, true, (51223/500000)⟩, ⟨38, true, (114169/1000000)⟩, ⟨148, true, (4721/15625)⟩, ⟨146, true, (145081/500000)⟩, ⟨138, true, (86511/200000)⟩, ⟨345, true, (31089/100000)⟩, ⟨239, true, (314669/1000000)⟩, ⟨78, true, (376959/1000000)⟩, ⟨18, true, (93807/200000)⟩, ⟨25, true, (341577/1000000)⟩, ⟨247, true, (132471/1000000)⟩, ⟨369, true, (61459/500000)⟩, ⟨67, true, (190959/1000000)⟩, ⟨789, true, (27561/200000)⟩, ⟨59, true, (108591/1000000)⟩, ⟨136, true, (49311/200000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨456, false, (55593/200000)⟩, ⟨389, false, (6579854846901/10040000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3460145153099/10040000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 28, 29, 32, 33, 35, 36, 45, 47, 48, 49, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [43, 29, 5, 23, 82, 73, 22], ⟨237, true, (94167/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, false⟩, [44, 30, 6, 24, 33, 66], ⟨278, true, (19669/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [44, 57, 18, 28, 70, 58, 54], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [44, 56, 19, 72, 10, 64, 34], ⟨367, true, (353/3125)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [45, 57, 20, 73, 75, 7, 23], ⟨467, true, (14983/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [44, 34, 71, 3, 85, 29, 80], ⟨17, true, (132899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [44, 9, 67, 69, 88, 87, 31], ⟨26, true, (159153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [45, 10, 68, 70, 21, 79, 77], ⟨126, true, (346893/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (346893/1000000)⟩, ⟨26, true, (159153/1000000)⟩, ⟨17, true, (132899/1000000)⟩, ⟨467, true, (14983/125000)⟩, ⟨367, true, (353/3125)⟩, ⟨579, true, (22547/200000)⟩, ⟨278, true, (19669/62500)⟩, ⟨237, true, (94167/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [46, 11, 69, 71, 45, 66], ⟨146, false, (500359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [47, 12, 70, 72, 21, 22], ⟨156, false, (118547/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [48, 13, 71, 73, 45, 67], ⟨568, false, (64831/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [46, 13, 71, 72, 10, 80, 9], ⟨267, true, (16687/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 7,9, true⟩, [47, 14, 72, 73, 71, 9, 41], ⟨679, true, (6621/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,9, false⟩, [17, 61, 73, 9, 72, 47], ⟨369, false, (68979/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [18, 62, 74, 10, 35, 24, 71], ⟨456, true, (151931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 66, 10, 70, 87, 7], ⟨127, true, (82053/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (82053/500000)⟩, ⟨456, true, (151931/1000000)⟩, ⟨369, false, (68979/200000)⟩, ⟨679, true, (6621/62500)⟩, ⟨267, true, (16687/100000)⟩, ⟨568, false, (64831/250000)⟩, ⟨156, false, (118547/250000)⟩, ⟨146, false, (500359/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [7, 67, 11, 71, 80, 47], ⟨137, true, (174817/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 68, 26, 70, 74, 35, 71], ⟨478, true, (150349/1000000)⟩⟩, ⟨.polynomial 57, [24, 95, 87], ⟨25, true, (171929/500000)⟩⟩, ⟨.polynomial 58, [97, 96, 29], ⟨45, true, (327557/1000000)⟩⟩, ⟨.polynomial 59, [97, 48, 29], ⟨56, true, (413987/1000000)⟩⟩, ⟨.polynomial 60, [28, 92, 84], ⟨234, true, (60527/200000)⟩⟩, ⟨.polynomial 61, [21, 88, 81], ⟨239, true, (187167/500000)⟩⟩, ⟨.polynomial 62, [92, 89, 20], ⟨259, true, (59747/200000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (59747/200000)⟩, ⟨239, true, (187167/500000)⟩, ⟨234, true, (60527/200000)⟩, ⟨56, true, (413987/1000000)⟩, ⟨45, true, (327557/1000000)⟩, ⟨25, true, (171929/500000)⟩, ⟨478, true, (150349/1000000)⟩, ⟨137, true, (174817/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [12, 91, 72], ⟨278, true, (35287/100000)⟩⟩, ⟨.polynomial 0, [88, 86, 10], ⟨345, true, (337931/1000000)⟩⟩, ⟨.polynomial 1, [87, 86, 28], ⟨358, true, (329231/1000000)⟩⟩, ⟨.polynomial 64, [10, 86, 38], ⟨139, true, (48399/125000)⟩⟩, ⟨.polynomial 65, [24, 88, 76], ⟨378, true, (3737/12500)⟩⟩, ⟨.polynomial 66, [89, 56, 30], ⟨389, true, (21807/62500)⟩⟩, ⟨.polynomial 67, [85, 25, 81], ⟨146, true, (38233/125000)⟩⟩, ⟨.polynomial 68, [86, 13, 80], ⟨148, true, (336349/1000000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (336349/1000000)⟩, ⟨146, true, (38233/125000)⟩, ⟨389, true, (21807/62500)⟩, ⟨378, true, (3737/12500)⟩, ⟨139, true, (48399/125000)⟩, ⟨358, true, (329231/1000000)⟩, ⟨345, true, (337931/1000000)⟩, ⟨278, true, (35287/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [85, 41, 83], ⟨156, true, (79007/250000)⟩⟩, ⟨.polynomial 70, [86, 41, 82], ⟨158, true, (48479/125000)⟩⟩, ⟨.polynomial 71, [85, 45, 21], ⟨169, true, (318311/1000000)⟩⟩, ⟨.polynomial 72, [84, 46, 64], ⟨189, true, (17509/50000)⟩⟩, ⟨.polynomial 3, [118, 112, 17, 53, 83], ⟨28, true, (59213/500000)⟩⟩, ⟨.polynomial 73, [113, 112, 67, 61, 80], ⟨15, true, (65873/500000)⟩⟩, ⟨.polynomial 74, [16, 100, 52, 12, 75], ⟨235, true, (147359/500000)⟩⟩, ⟨.polynomial 6, [17, 100, 0, 102, 77], ⟨236, true, (119737/1000000)⟩⟩]
def state13 : List Endpoint := [⟨236, true, (119737/1000000)⟩, ⟨235, true, (147359/500000)⟩, ⟨15, true, (65873/500000)⟩, ⟨28, true, (59213/500000)⟩, ⟨189, true, (17509/50000)⟩, ⟨169, true, (318311/1000000)⟩, ⟨158, true, (48479/125000)⟩, ⟨156, true, (79007/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨236, true, (119737/1000000)⟩, ⟨235, true, (147359/500000)⟩, ⟨15, true, (65873/500000)⟩, ⟨28, true, (59213/500000)⟩, ⟨189, true, (17509/50000)⟩, ⟨169, true, (318311/1000000)⟩, ⟨158, true, (48479/125000)⟩, ⟨156, true, (79007/250000)⟩, ⟨148, true, (336349/1000000)⟩, ⟨146, true, (38233/125000)⟩, ⟨389, true, (21807/62500)⟩, ⟨378, true, (3737/12500)⟩, ⟨139, true, (48399/125000)⟩, ⟨358, true, (329231/1000000)⟩, ⟨345, true, (337931/1000000)⟩, ⟨278, true, (35287/100000)⟩, ⟨259, true, (59747/200000)⟩, ⟨239, true, (187167/500000)⟩, ⟨234, true, (60527/200000)⟩, ⟨56, true, (413987/1000000)⟩, ⟨45, true, (327557/1000000)⟩, ⟨25, true, (171929/500000)⟩, ⟨137, true, (174817/1000000)⟩, ⟨127, true, (82053/500000)⟩, ⟨456, true, (151931/1000000)⟩, ⟨369, false, (68979/200000)⟩, ⟨679, true, (6621/62500)⟩, ⟨568, false, (64831/250000)⟩, ⟨156, false, (118547/250000)⟩, ⟨126, true, (346893/1000000)⟩, ⟨26, true, (159153/1000000)⟩, ⟨17, true, (132899/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨56, false, (638979/1000000)⟩, ⟨378, false, (420481/1000000)⟩, ⟨567, true, (32507/250000)⟩, ⟨457, true, (141557/1000000)⟩, ⟨179, true, (191/1600)⟩, ⟨135, false, (68911/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (284367/1000000)⟩, ⟨149, true, (132561/1000000)⟩, ⟨138, true, (86511/200000)⟩, ⟨78, true, (376959/1000000)⟩, ⟨18, true, (93807/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 37, 40, 44, 49, 50, 51, 52, 53, 54, 55, 60, 63, 64, 71, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [18, 67, 79, 14, 49], ⟨245, true, (249311/1000000)⟩⟩, ⟨.polynomial 75, [15, 42, 74, 66, 49], ⟨145, true, (33111/250000)⟩⟩, ⟨.polynomial 76, [22, 65, 4, 67, 41], ⟨59, true, (17449/125000)⟩⟩, ⟨.polynomial 10, [17, 66, 74, 68, 42], ⟨359, true, (265617/1000000)⟩⟩, ⟨.polynomial 77, [28, 67, 69, 11, 43], ⟨569, true, (71111/500000)⟩⟩, ⟨.polynomial 78, [71, 68, 70, 11, 44], ⟨589, true, (29227/200000)⟩⟩, ⟨.polynomial 79, [59, 44, 46, 4, 79], ⟨125, false, (16321/20000)⟩⟩, ⟨.polynomial 80, [80, 70, 19, 5, 45], ⟨149, true, (42019/250000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (42019/250000)⟩, ⟨125, false, (16321/20000)⟩, ⟨589, true, (29227/200000)⟩, ⟨569, true, (71111/500000)⟩, ⟨359, true, (265617/1000000)⟩, ⟨59, true, (17449/125000)⟩, ⟨145, true, (33111/250000)⟩, ⟨245, true, (249311/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [27, 67, 89, 43, 35], ⟨67, true, (195097/1000000)⟩⟩, ⟨.polynomial 12, [12, 22, 92, 89, 61], ⟨38, true, (12541/100000)⟩⟩, ⟨.polynomial 17, [21, 7, 20, 94, 78, 93, 68], ⟨789, true, (15827/100000)⟩⟩, ⟨.polynomial 82, [16, 95, 6, 42, 74, 2, 39], ⟨79, true, (17569/125000)⟩⟩, ⟨.polynomial 18, [44, 2, 80, 95, 8, 55, 66], ⟨357, true, (102001/500000)⟩⟩, ⟨.polynomial 83, [56, 30, 2, 100, 1, 93, 67], ⟨237, true, (96349/500000)⟩⟩, ⟨.polynomial 20, [75, 100, 95, 85, 58, 84, 61], ⟨16, true, (77227/250000)⟩⟩, ⟨.polynomial 21, [74, 101, 58, 85, 96, 2, 62], ⟨67, true, (223897/1000000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (223897/1000000)⟩, ⟨16, true, (77227/250000)⟩, ⟨237, true, (96349/500000)⟩, ⟨357, true, (102001/500000)⟩, ⟨79, true, (17569/125000)⟩, ⟨789, true, (15827/100000)⟩, ⟨38, true, (12541/100000)⟩, ⟨67, true, (195097/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [75, 17, 31, 86, 92, 3, 63], ⟨267, true, (170697/1000000)⟩⟩, ⟨.polynomial 85, [26, 4, 79, 31, 81, 87, 55], ⟨467, true, (4647/31250)⟩⟩, ⟨.polynomial 22, [82, 31, 78, 32, 26, 5, 56], ⟨478, true, (189609/1000000)⟩⟩, ⟨.polynomial 86, [18, 41, 55, 59, 96, 92, 57], ⟨247, true, (215321/1000000)⟩⟩, ⟨.polynomial 87, [83, 92, 12, 90, 85, 65, 45], ⟨145, true, (136881/1000000)⟩⟩, ⟨.polynomial 87, [84, 93, 13, 91, 86, 66, 60], ⟨369, true, (3857/25000)⟩⟩, ⟨.polynomial 88, [106, 32, 65, 18, 105, 90, 78], ⟨578, true, (29357/125000)⟩⟩, ⟨.polynomial 89, [67, 55, 27, 107, 105, 0, 77], ⟨157, true, (61201/500000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (61201/500000)⟩, ⟨578, true, (29357/125000)⟩, ⟨369, true, (3857/25000)⟩, ⟨145, true, (136881/1000000)⟩, ⟨247, true, (215321/1000000)⟩, ⟨478, true, (189609/1000000)⟩, ⟨467, true, (4647/31250)⟩, ⟨267, true, (170697/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨157, true, (61201/500000)⟩, ⟨578, true, (29357/125000)⟩, ⟨369, true, (3857/25000)⟩, ⟨145, true, (136881/1000000)⟩, ⟨247, true, (215321/1000000)⟩, ⟨478, true, (189609/1000000)⟩, ⟨467, true, (4647/31250)⟩, ⟨267, true, (170697/1000000)⟩, ⟨67, true, (223897/1000000)⟩, ⟨16, true, (77227/250000)⟩, ⟨237, true, (96349/500000)⟩, ⟨357, true, (102001/500000)⟩, ⟨149, true, (42019/250000)⟩, ⟨125, false, (16321/20000)⟩, ⟨589, true, (29227/200000)⟩, ⟨569, true, (71111/500000)⟩, ⟨59, true, (17449/125000)⟩, ⟨236, true, (119737/1000000)⟩, ⟨169, true, (318311/1000000)⟩, ⟨158, true, (48479/125000)⟩, ⟨378, true, (3737/12500)⟩, ⟨358, true, (329231/1000000)⟩, ⟨345, true, (337931/1000000)⟩, ⟨259, true, (59747/200000)⟩, ⟨45, true, (327557/1000000)⟩, ⟨25, true, (171929/500000)⟩, ⟨127, true, (82053/500000)⟩, ⟨679, true, (6621/62500)⟩, ⟨568, false, (64831/250000)⟩, ⟨156, false, (118547/250000)⟩, ⟨126, true, (346893/1000000)⟩, ⟨26, true, (159153/1000000)⟩, ⟨579, true, (22547/200000)⟩, ⟨56, false, (638979/1000000)⟩, ⟨378, false, (420481/1000000)⟩, ⟨179, true, (191/1600)⟩, ⟨135, false, (68911/100000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨78, true, (376959/1000000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 21, 24, 29, 30, 35, 37, 38, 40, 44, 45, 47, 50, 51, 52, 53, 54, 56, 57, 58, 61, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [25, 55, 68, 9, 75, 30, 29], ⟨27, true, (196057/1000000)⟩⟩, ⟨.polynomial 91, [76, 19, 33, 10, 17, 56, 30], ⟨79, true, (81623/500000)⟩⟩, ⟨.polynomial 27, [24, 57, 63, 59, 65, 2, 43], ⟨137, true, (185131/1000000)⟩⟩, ⟨.polynomial 29, [77, 30, 17, 11, 19, 55, 50], ⟨567, true, (6801/50000)⟩⟩, ⟨.polynomial 31, [81, 56, 15, 76, 79, 64, 32], ⟨37, true, (298747/1000000)⟩⟩, ⟨.polynomial 92, [27, 57, 66, 10, 68, 6, 39], ⟨456, true, (168623/1000000)⟩⟩, ⟨.polynomial 93, [28, 41, 9, 65, 70, 38, 42], ⟨479, true, (47637/250000)⟩⟩, ⟨.polynomial 94, [26, 66, 45, 39, 28, 42, 43], ⟨789, true, (180137/1000000)⟩⟩]
def state17 : List Endpoint := [⟨789, true, (180137/1000000)⟩, ⟨479, true, (47637/250000)⟩, ⟨456, true, (168623/1000000)⟩, ⟨37, true, (298747/1000000)⟩, ⟨567, true, (6801/50000)⟩, ⟨137, true, (185131/1000000)⟩, ⟨79, true, (81623/500000)⟩, ⟨27, true, (196057/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [7, 83, 76], ⟨25, true, (382057/1000000)⟩⟩, ⟨.polynomial 95, [4, 84, 20], ⟨35, true, (595749/1000000)⟩⟩, ⟨.polynomial 96, [5, 8, 69], ⟨39, true, (554993/1000000)⟩⟩, ⟨.polynomial 36, [86, 19, 7], ⟨56, true, (452917/1000000)⟩⟩, ⟨.polynomial 97, [87, 60, 13], ⟨78, false, (548639/1000000)⟩⟩, ⟨.polynomial 97, [88, 52, 14], ⟨58, true, (140963/200000)⟩⟩, ⟨.polynomial 37, [23, 86, 68], ⟨18, true, (123727/250000)⟩⟩, ⟨.polynomial 38, [23, 87, 67], ⟨78, true, (409897/1000000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (409897/1000000)⟩, ⟨18, true, (123727/250000)⟩, ⟨58, true, (140963/200000)⟩, ⟨78, false, (548639/1000000)⟩, ⟨56, true, (452917/1000000)⟩, ⟨39, true, (554993/1000000)⟩, ⟨35, true, (595749/1000000)⟩, ⟨25, true, (382057/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [24, 3, 68], ⟨68, false, (115871/500000)⟩⟩, ⟨.polynomial 39, [25, 15, 44], ⟨69, true, (493079/1000000)⟩⟩, ⟨.polynomial 98, [16, 65, 10], ⟨78, false, (66639/125000)⟩⟩, ⟨.polynomial 98, [3, 17, 11], ⟨89, true, (2354/3125)⟩⟩, ⟨.polynomial 98, [4, 67, 12], ⟨79, false, (286461/1000000)⟩⟩, ⟨.polynomial 98, [5, 19, 68], ⟨789, false, (37919/125000)⟩⟩, ⟨.polynomial 40, [39, 91, 85], ⟨234, true, (305737/1000000)⟩⟩, ⟨.polynomial 41, [33, 89, 82], ⟨239, true, (189349/500000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (189349/500000)⟩, ⟨234, true, (305737/1000000)⟩, ⟨789, false, (37919/125000)⟩, ⟨79, false, (286461/1000000)⟩, ⟨89, true, (2354/3125)⟩, ⟨78, false, (66639/125000)⟩, ⟨69, true, (493079/1000000)⟩, ⟨68, false, (115871/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [92, 50, 24], ⟨125, true, (94877/250000)⟩⟩, ⟨.polynomial 100, [32, 92, 77], ⟨278, true, (356697/1000000)⟩⟩, ⟨.polynomial 42, [89, 87, 20], ⟨345, true, (354623/1000000)⟩⟩, ⟨.polynomial 101, [61, 86, 5], ⟨389, false, (630833/1000000)⟩⟩, ⟨.polynomial 48, [85, 34, 83], ⟨146, true, (20919/62500)⟩⟩, ⟨.polynomial 49, [86, 34, 82], ⟨148, true, (375609/1000000)⟩⟩, ⟨.polynomial 102, [61, 13], ⟨28, true, (123099/1000000)⟩⟩, ⟨.polynomial 103, [51, 12], ⟨38, true, (35791/250000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (35791/250000)⟩, ⟨28, true, (123099/1000000)⟩, ⟨148, true, (375609/1000000)⟩, ⟨146, true, (20919/62500)⟩, ⟨389, false, (630833/1000000)⟩, ⟨345, true, (354623/1000000)⟩, ⟨278, true, (356697/1000000)⟩, ⟨125, true, (94877/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [9], ⟨123, true, (305737/1000000)⟩⟩, ⟨.polynomial 55, [36], ⟨134, false, (863119/1000000)⟩⟩, ⟨.polynomial 56, [7], ⟨135, false, (645377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [84, 94, 33, 30, 59, 8, 93], ⟨457, true, (1359/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [85, 95, 34, 31, 24, 97, 51], ⟨567, true, (150401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [86, 96, 35, 32, 23, 58, 51], ⟨578, true, (60913/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 1, 46, 113, 111, 94, 56], ⟨179, true, (3931/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [87, 1, 23, 114, 89, 81], ⟨378, false, (84003/200000)⟩⟩]
def state21 : List Endpoint := [⟨378, false, (84003/200000)⟩, ⟨179, true, (3931/31250)⟩, ⟨578, true, (60913/250000)⟩, ⟨567, true, (150401/1000000)⟩, ⟨457, true, (1359/8000)⟩, ⟨135, false, (645377/1000000)⟩, ⟨134, false, (863119/1000000)⟩, ⟨123, true, (305737/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨378, false, (84003/200000)⟩, ⟨179, true, (3931/31250)⟩, ⟨578, true, (60913/250000)⟩, ⟨567, true, (150401/1000000)⟩, ⟨457, true, (1359/8000)⟩, ⟨135, false, (645377/1000000)⟩, ⟨134, false, (863119/1000000)⟩, ⟨123, true, (305737/1000000)⟩, ⟨38, true, (35791/250000)⟩, ⟨28, true, (123099/1000000)⟩, ⟨148, true, (375609/1000000)⟩, ⟨146, true, (20919/62500)⟩, ⟨389, false, (630833/1000000)⟩, ⟨345, true, (354623/1000000)⟩, ⟨278, true, (356697/1000000)⟩, ⟨125, true, (94877/250000)⟩, ⟨239, true, (189349/500000)⟩, ⟨79, false, (286461/1000000)⟩, ⟨89, true, (2354/3125)⟩, ⟨78, false, (66639/125000)⟩, ⟨69, true, (493079/1000000)⟩, ⟨78, true, (409897/1000000)⟩, ⟨18, true, (123727/250000)⟩, ⟨58, true, (140963/200000)⟩, ⟨39, true, (554993/1000000)⟩, ⟨35, true, (595749/1000000)⟩, ⟨25, true, (382057/1000000)⟩, ⟨789, true, (180137/1000000)⟩, ⟨479, true, (47637/250000)⟩, ⟨456, true, (168623/1000000)⟩, ⟨137, true, (185131/1000000)⟩, ⟨79, true, (81623/500000)⟩, ⟨157, true, (61201/500000)⟩, ⟨369, true, (3857/25000)⟩, ⟨247, true, (215321/1000000)⟩, ⟨67, true, (223897/1000000)⟩, ⟨149, true, (42019/250000)⟩, ⟨125, false, (16321/20000)⟩, ⟨59, true, (17449/125000)⟩, ⟨259, true, (59747/200000)⟩, ⟨127, true, (82053/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 37, 38, 40, 42, 44, 48, 52, 53, 56, 63, 66, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [51, 2, 21, 75, 51], ⟨578, false, (186799/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [20, 55, 74, 36, 18, 51], ⟨69, false, (620663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,9, false⟩, [21, 56, 75, 37, 26, 63, 14], ⟨369, false, (148849/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [22, 57, 76, 38, 26, 5], ⟨568, true, (165457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [23, 58, 77, 39, 22, 31], ⟨689, true, (10177/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 0, 25, 78, 82, 77, 21], ⟨236, true, (123313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [56, 1, 26, 79, 15, 73], ⟨268, true, (19301/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [57, 34, 38, 28, 84, 79, 23], ⟨237, true, (14163/62500)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (14163/62500)⟩, ⟨268, true, (19301/200000)⟩, ⟨236, true, (123313/1000000)⟩, ⟨689, true, (10177/62500)⟩, ⟨568, true, (165457/1000000)⟩, ⟨369, false, (148849/500000)⟩, ⟨69, false, (620663/1000000)⟩, ⟨578, false, (186799/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 67, 48, 42, 47, 68, 66], ⟨579, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 41, 49, 78, 3, 72, 52], ⟨367, true, (57523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [57, 39, 73, 75, 17, 81, 25], ⟨126, true, (183343/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [58, 40, 74, 76, 16, 52], ⟨156, false, (447987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [59, 41, 75, 77, 73, 40, 3], ⟨679, true, (1827/15625)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [58, 9, 75, 76, 5, 82, 27], ⟨267, true, (193503/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,1, true⟩, [2, 71, 17, 46, 29, 3], ⟨127, true, (44743/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, true⟩, [3, 72, 18, 47, 20, 78], ⟨357, false, (38707/125000)⟩⟩]
def state23 : List Endpoint := [⟨357, false, (38707/125000)⟩, ⟨127, true, (44743/250000)⟩, ⟨267, true, (193503/1000000)⟩, ⟨679, true, (1827/15625)⟩, ⟨156, false, (447987/1000000)⟩, ⟨126, true, (183343/500000)⟩, ⟨367, true, (57523/500000)⟩, ⟨579, true, (114829/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 58, [92, 91, 20], ⟨45, true, (2847/8000)⟩⟩, ⟨.polynomial 104, [92, 38, 19], ⟨58, true, (746549/1000000)⟩⟩, ⟨.polynomial 105, [53, 49, 5], ⟨69, true, (504071/1000000)⟩⟩, ⟨.polynomial 105, [17, 50, 6], ⟨67, false, (340489/1000000)⟩⟩, ⟨.polynomial 106, [93, 1, 15], ⟨89, true, (759903/1000000)⟩⟩, ⟨.polynomial 60, [15, 91, 86], ⟨234, true, (309313/1000000)⟩⟩, ⟨.polynomial 107, [91, 7, 54], ⟨125, true, (197187/500000)⟩⟩, ⟨.polynomial 62, [92, 91, 14], ⟨259, true, (300829/1000000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (300829/1000000)⟩, ⟨125, true, (197187/500000)⟩, ⟨234, true, (309313/1000000)⟩, ⟨89, true, (759903/1000000)⟩, ⟨67, false, (340489/1000000)⟩, ⟨69, true, (504071/1000000)⟩, ⟨58, true, (746549/1000000)⟩, ⟨45, true, (2847/8000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 63, [10, 17, 78], ⟨278, true, (11969/31250)⟩⟩, ⟨.polynomial 1, [88, 87, 21], ⟨358, true, (351457/1000000)⟩⟩, ⟨.polynomial 64, [56, 87, 27], ⟨139, true, (403923/1000000)⟩⟩, ⟨.polynomial 65, [17, 89, 81], ⟨378, true, (150523/500000)⟩⟩, ⟨.polynomial 66, [90, 61, 23], ⟨389, true, (6408/15625)⟩⟩, ⟨.polynomial 69, [61, 32, 86], ⟨156, true, (365803/1000000)⟩⟩, ⟨.polynomial 70, [62, 32, 85], ⟨158, true, (229527/500000)⟩⟩, ⟨.polynomial 71, [88, 32, 18], ⟨169, true, (8393/25000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (8393/25000)⟩, ⟨158, true, (229527/500000)⟩, ⟨156, true, (365803/1000000)⟩, ⟨389, true, (6408/15625)⟩, ⟨378, true, (150523/500000)⟩, ⟨139, true, (403923/1000000)⟩, ⟨358, true, (351457/1000000)⟩, ⟨278, true, (11969/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨169, true, (8393/25000)⟩, ⟨158, true, (229527/500000)⟩, ⟨156, true, (365803/1000000)⟩, ⟨389, true, (6408/15625)⟩, ⟨378, true, (150523/500000)⟩, ⟨139, true, (403923/1000000)⟩, ⟨358, true, (351457/1000000)⟩, ⟨278, true, (11969/31250)⟩, ⟨259, true, (300829/1000000)⟩, ⟨125, true, (197187/500000)⟩, ⟨234, true, (309313/1000000)⟩, ⟨89, true, (759903/1000000)⟩, ⟨67, false, (340489/1000000)⟩, ⟨69, true, (504071/1000000)⟩, ⟨58, true, (746549/1000000)⟩, ⟨45, true, (2847/8000)⟩, ⟨357, false, (38707/125000)⟩, ⟨679, true, (1827/15625)⟩, ⟨156, false, (447987/1000000)⟩, ⟨126, true, (183343/500000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨369, false, (148849/500000)⟩, ⟨69, false, (620663/1000000)⟩, ⟨578, false, (186799/500000)⟩, ⟨378, false, (84003/200000)⟩, ⟨179, true, (3931/31250)⟩, ⟨457, true, (1359/8000)⟩, ⟨135, false, (645377/1000000)⟩, ⟨134, false, (863119/1000000)⟩, ⟨123, true, (305737/1000000)⟩, ⟨38, true, (35791/250000)⟩, ⟨148, true, (375609/1000000)⟩, ⟨146, true, (20919/62500)⟩, ⟨389, false, (630833/1000000)⟩, ⟨345, true, (354623/1000000)⟩, ⟨78, true, (409897/1000000)⟩, ⟨18, true, (123727/250000)⟩, ⟨35, true, (595749/1000000)⟩, ⟨25, true, (382057/1000000)⟩, ⟨789, true, (180137/1000000)⟩, ⟨456, true, (168623/1000000)⟩, ⟨149, true, (42019/250000)⟩, ⟨59, true, (17449/125000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 42, 43, 44, 45, 53, 54, 57, 58, 59, 61, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 104, 105, 106, 107, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [56, 25, 39], ⟨189, true, (398929/1000000)⟩⟩, ⟨.polynomial 3, [74, 15, 39, 31, 55], ⟨28, true, (8851/62500)⟩⟩, ⟨.polynomial 73, [16, 73, 44, 38, 54], ⟨15, true, (9877/62500)⟩⟩, ⟨.polynomial 74, [13, 67, 32, 37, 31], ⟨235, true, (19857/62500)⟩⟩, ⟨.polynomial 6, [14, 67, 0, 69, 53], ⟨236, true, (31421/250000)⟩⟩, ⟨.polynomial 108, [21, 38, 11, 67, 9], ⟨359, false, (270151/500000)⟩⟩, ⟨.polynomial 75, [40, 47, 72, 67, 54], ⟨145, true, (7519/50000)⟩⟩, ⟨.polynomial 76, [22, 66, 4, 68, 50], ⟨59, true, (156187/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (156187/1000000)⟩, ⟨145, true, (7519/50000)⟩, ⟨359, false, (270151/500000)⟩, ⟨236, true, (31421/250000)⟩, ⟨235, true, (19857/62500)⟩, ⟨15, true, (9877/62500)⟩, ⟨28, true, (8851/62500)⟩, ⟨189, true, (398929/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 109, [4, 1, 17, 42, 35], ⟨245, true, (290731/1000000)⟩⟩, ⟨.polynomial 10, [43, 68, 73, 70, 52], ⟨359, true, (27069/100000)⟩⟩, ⟨.polynomial 10, [44, 69, 74, 71, 4], ⟨145, true, (30661/200000)⟩⟩, ⟨.polynomial 77, [51, 70, 72, 13, 54], ⟨569, true, (162423/1000000)⟩⟩, ⟨.polynomial 80, [78, 71, 17, 1, 39], ⟨149, true, (39191/200000)⟩⟩, ⟨.polynomial 110, [83, 30, 26, 68, 25], ⟨689, true, (169617/1000000)⟩⟩, ⟨.polynomial 111, [86, 21, 49, 82, 37], ⟨27, true, (98689/500000)⟩⟩, ⟨.polynomial 112, [13, 18, 26, 84, 65], ⟨38, true, (146891/1000000)⟩⟩]
def state27 : List Endpoint := [⟨38, true, (146891/1000000)⟩, ⟨27, true, (98689/500000)⟩, ⟨689, true, (169617/1000000)⟩, ⟨149, true, (39191/200000)⟩, ⟨569, true, (162423/1000000)⟩, ⟨145, true, (30661/200000)⟩, ⟨359, true, (27069/100000)⟩, ⟨245, true, (290731/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [36, 0, 78, 30, 6, 51, 68], ⟨357, true, (45009/200000)⟩⟩, ⟨.polynomial 113, [53, 84, 16, 2, 88, 24, 69], ⟨127, true, (36597/200000)⟩⟩, ⟨.polynomial 20, [75, 55, 88, 82, 54, 81, 65], ⟨16, true, (20379/62500)⟩⟩, ⟨.polynomial 21, [74, 56, 54, 82, 89, 2, 66], ⟨67, true, (246687/1000000)⟩⟩, ⟨.polynomial 22, [80, 26, 76, 54, 51, 3, 47], ⟨478, true, (232723/1000000)⟩⟩, ⟨.polynomial 114, [12, 26, 82, 50, 29, 87, 48], ⟨249, true, (549511/1000000)⟩⟩, ⟨.polynomial 115, [83, 17, 30, 87, 0, 85, 43], ⟨245, true, (304907/1000000)⟩⟩, ⟨.polynomial 87, [82, 88, 10, 86, 84, 68, 44], ⟨145, true, (167291/1000000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (167291/1000000)⟩, ⟨245, true, (304907/1000000)⟩, ⟨249, true, (549511/1000000)⟩, ⟨478, true, (232723/1000000)⟩, ⟨67, true, (246687/1000000)⟩, ⟨16, true, (20379/62500)⟩, ⟨127, true, (36597/200000)⟩, ⟨357, true, (45009/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨145, true, (167291/1000000)⟩, ⟨245, true, (304907/1000000)⟩, ⟨478, true, (232723/1000000)⟩, ⟨67, true, (246687/1000000)⟩, ⟨16, true, (20379/62500)⟩, ⟨127, true, (36597/200000)⟩, ⟨357, true, (45009/200000)⟩, ⟨689, true, (169617/1000000)⟩, ⟨569, true, (162423/1000000)⟩, ⟨359, true, (27069/100000)⟩, ⟨59, true, (156187/1000000)⟩, ⟨189, true, (398929/1000000)⟩, ⟨169, true, (8393/25000)⟩, ⟨158, true, (229527/500000)⟩, ⟨389, true, (6408/15625)⟩, ⟨358, true, (351457/1000000)⟩, ⟨259, true, (300829/1000000)⟩, ⟨58, true, (746549/1000000)⟩, ⟨679, true, (1827/15625)⟩, ⟨156, false, (447987/1000000)⟩, ⟨126, true, (183343/500000)⟩, ⟨579, true, (114829/1000000)⟩, ⟨69, false, (620663/1000000)⟩, ⟨378, false, (84003/200000)⟩, ⟨179, true, (3931/31250)⟩, ⟨457, true, (1359/8000)⟩, ⟨135, false, (645377/1000000)⟩, ⟨146, true, (20919/62500)⟩, ⟨345, true, (354623/1000000)⟩, ⟨78, true, (409897/1000000)⟩, ⟨18, true, (123727/250000)⟩, ⟨138, true, (86511/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (26438663729/31500500000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 6, 7, 10, 12, 14, 16, 23, 24, 25, 27, 30, 32, 38, 41, 42, 43, 44, 46, 48, 49, 50, 51, 56, 58, 59, 60, 68, 70, 75, 76, 77, 79, 82, 83, 84, 85, 86, 87, 89, 90, 92, 94, 95, 96] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [48, 14, 29, 9, 17, 41, 35], ⟨578, true, (130181/500000)⟩⟩, ⟨.polynomial 89, [31, 22, 12, 49, 48, 0, 35], ⟨157, true, (134791/1000000)⟩⟩, ⟨.polynomial 91, [50, 14, 23, 6, 12, 39, 21], ⟨79, true, (37139/200000)⟩⟩, ⟨.polynomial 116, [4, 40, 28, 23, 48, 30, 22], ⟨247, true, (135913/500000)⟩⟩, ⟨.polynomial 27, [32, 41, 46, 43, 47, 2, 36], ⟨137, true, (9743/50000)⟩⟩, ⟨.polynomial 117, [53, 12, 34, 13, 22, 23, 27], ⟨578, true, (136663/500000)⟩⟩, ⟨.polynomial 92, [34, 42, 48, 8, 49, 0, 29], ⟨456, true, (19057/100000)⟩⟩, ⟨.polynomial 93, [35, 31, 7, 48, 51, 28, 33], ⟨479, true, (216707/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (216707/1000000)⟩, ⟨456, true, (19057/100000)⟩, ⟨578, true, (136663/500000)⟩, ⟨137, true, (9743/50000)⟩, ⟨247, true, (135913/500000)⟩, ⟨79, true, (37139/200000)⟩, ⟨157, true, (134791/1000000)⟩, ⟨578, true, (130181/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 94, [21, 49, 39, 29, 23, 32, 34], ⟨789, true, (6613/31250)⟩⟩, ⟨.polynomial 38, [12, 55, 45], ⟨78, true, (432687/1000000)⟩⟩, ⟨.polynomial 98, [7, 44, 1], ⟨78, false, (29949/62500)⟩⟩, ⟨.polynomial 98, [1, 8, 45], ⟨789, false, (258113/1000000)⟩⟩, ⟨.polynomial 118, [18, 7, 10], ⟨135, true, (69337/125000)⟩⟩, ⟨.polynomial 56, [0], ⟨345, false, (55663/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 7,9, false⟩, [3, 50, 60, 17, 11, 2], ⟨679, false, (24377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 54, 20, 11, 31, 55, 53], ⟨579, true, (115051/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (115051/1000000)⟩, ⟨679, false, (24377/200000)⟩, ⟨345, false, (55663/125000)⟩, ⟨135, true, (69337/125000)⟩, ⟨789, false, (258113/1000000)⟩, ⟨78, false, (29949/62500)⟩, ⟨78, true, (432687/1000000)⟩, ⟨789, true, (6613/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨579, true, (115051/1000000)⟩, ⟨679, false, (24377/200000)⟩, ⟨345, false, (55663/125000)⟩, ⟨479, true, (216707/1000000)⟩, ⟨456, true, (19057/100000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 8, 9, 57, 58, 59] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [2, 4, 6, 7, 5, 3, 0], ⟨679, true, (1543/12500)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (1543/12500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP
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
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 0) (u := 2) (low := (1543/12500)) (high := (24377/200000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmmmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmppm
