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

/-! The scalar contradiction of the CR/SH route Rppmmmpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmppp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨179, false, (64740828741/200000000000)⟩, ⟨159, false, (17537877/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (6579854846901/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1631806073/1968781250)⟩, ⟨25, false, (1045375531431/1568750000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,7,9) true (64740828741/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((64740828741/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (17537877/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((17537877/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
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
    cap_seed hs (0,2,5) true (1045375531431/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1045375531431/1568750000000))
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
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 0 5 7 8
def clause : Clause := [[(-1,[57, 368]), (1,[578, 36]), (-1,[78, 356]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(-1,[36, 178]), (-1,[367, 18]), (1,[67, 138]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (-1,[367, 568]), (1,[368, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (-1,[367, 578]), (1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (-1,[367, 15]), (1,[137, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 7 0 1 6 8
def clause : Clause := [[(1,[16, 378]), (-1,[168, 37]), (-1,[68, 137]), (-1,[18, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 8 3 5 6 9
def clause : Clause := [[(-1,[356, 789]), (1,[569, 378]), (-1,[369, 578]), (-1,[359, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 80, 54], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [20, 81, 75], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [93, 83, 90, 88, 28], ⟨13, true, (54917/500000)⟩⟩, ⟨.polynomial 3, [94, 82, 92, 88, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [90, 78, 89, 84, 23], ⟨37, true, (230777/1000000)⟩⟩, ⟨.polynomial 5, [84, 81, 83, 82, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [86, 79, 84, 80, 25], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [98, 67, 4, 79, 32], ⟨123, true, (114841/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (114841/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨37, true, (230777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (54917/500000)⟩, ⟨578, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 60, 65, 64, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [65, 57, 64, 60, 15], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [4, 64, 90, 66, 34], ⟨157, true, (53249/500000)⟩⟩, ⟨.polynomial 11, [97, 47, 5, 64, 19], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 12, [92, 3, 91, 66, 36], ⟨578, true, (116447/500000)⟩⟩, ⟨.polynomial 13, [92, 54, 1, 55, 35], ⟨589, true, (22719/200000)⟩⟩, ⟨.polynomial 14, [102, 74, 97, 6, 28], ⟨13, true, (6887/62500)⟩⟩, ⟨.polynomial 15, [0, 51, 91, 71, 19], ⟨15, true, (108391/1000000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (108391/1000000)⟩, ⟨13, true, (6887/62500)⟩, ⟨589, true, (22719/200000)⟩, ⟨578, true, (116447/500000)⟩, ⟨59, true, (53249/500000)⟩, ⟨157, true, (53249/500000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 47, 82, 55, 19], ⟨127, true, (100663/1000000)⟩⟩, ⟨.polynomial 17, [97, 81, 91, 84, 15], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [100, 72, 98, 76, 17], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 19, [95, 5, 92, 55, 19], ⟨59, true, (108849/1000000)⟩⟩, ⟨.polynomial 20, [51, 106, 67, 4, 72, 100, 39], ⟨137, true, (68871/500000)⟩⟩, ⟨.polynomial 21, [68, 1, 66, 101, 67, 100, 45], ⟨789, true, (137887/1000000)⟩⟩, ⟨.polynomial 22, [55, 112, 97, 91, 99, 90, 35], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 23, [107, 88, 65, 110, 102, 91, 44], ⟨256, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (131659/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (137887/1000000)⟩, ⟨137, true, (68871/500000)⟩, ⟨59, true, (108849/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨127, true, (100663/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 73, 98, 79, 103, 74, 22], ⟨36, true, (196509/1000000)⟩⟩, ⟨.polynomial 25, [116, 68, 111, 93, 114, 84, 40], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [112, 57, 80, 103, 106, 78, 25], ⟨158, true, (16683/50000)⟩⟩, ⟨.polynomial 27, [2, 58, 77, 104, 22, 60, 32], ⟨67, true, (50113/500000)⟩⟩, ⟨.polynomial 28, [83, 59, 78, 1, 82, 61, 33], ⟨567, true, (100137/1000000)⟩⟩, ⟨.polynomial 29, [84, 58, 77, 2, 82, 62, 34], ⟨569, true, (126531/1000000)⟩⟩, ⟨.polynomial 30, [102, 64, 99, 80, 22, 68, 39], ⟨267, true, (12333/125000)⟩⟩, ⟨.polynomial 31, [117, 59, 85, 106, 111, 80, 30], ⟨568, true, (196509/1000000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (196509/1000000)⟩, ⟨267, true, (12333/125000)⟩, ⟨569, true, (126531/1000000)⟩, ⟨567, true, (100137/1000000)⟩, ⟨67, true, (50113/500000)⟩, ⟨158, true, (16683/50000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨36, true, (196509/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨568, true, (196509/1000000)⟩, ⟨267, true, (12333/125000)⟩, ⟨569, true, (126531/1000000)⟩, ⟨567, true, (100137/1000000)⟩, ⟨67, true, (50113/500000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (137887/1000000)⟩, ⟨137, true, (68871/500000)⟩, ⟨59, true, (108849/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨127, true, (100663/1000000)⟩, ⟨15, true, (108391/1000000)⟩, ⟨578, true, (116447/500000)⟩, ⟨157, true, (53249/500000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (230777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨179, false, (64740828741/200000000000)⟩, ⟨159, false, (17537877/50200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1631806073/1968781250)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 25, 27, 28, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 87, 88, 89, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 111, 112, 114, 118, 120, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 43, 55, 56, 65, 48, 26], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 33, [14, 81, 71], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 34, [41, 8, 63], ⟨56, false, (293493/500000)⟩⟩, ⟨.polynomial 35, [42, 23, 83], ⟨357, false, (276359/500000)⟩⟩, ⟨.polynomial 36, [85, 84, 16], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 37, [10, 82, 55], ⟨48, true, (317659/1000000)⟩⟩, ⟨.polynomial 38, [86, 10, 9], ⟨56, true, (293363/1000000)⟩⟩, ⟨.polynomial 39, [87, 43, 23], ⟨78, false, (550601/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, false, (550601/1000000)⟩, ⟨56, true, (293363/1000000)⟩, ⟨48, true, (317659/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (276359/500000)⟩, ⟨56, false, (293493/500000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨479, true, (19969/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [16, 85, 54], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 41, [13, 86, 51], ⟨78, true, (143113/500000)⟩⟩, ⟨.polynomial 42, [14, 29, 51], ⟨69, true, (59293/200000)⟩⟩, ⟨.polynomial 43, [85, 18, 72], ⟨235, true, (317659/1000000)⟩⟩, ⟨.polynomial 44, [19, 81, 12], ⟨258, true, (26323/62500)⟩⟩, ⟨.polynomial 45, [14, 81, 54], ⟨269, true, (35583/125000)⟩⟩, ⟨.polynomial 46, [75, 74, 17], ⟨357, true, (286137/1000000)⟩⟩, ⟨.polynomial 47, [76, 73, 17], ⟨359, true, (312531/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (312531/1000000)⟩, ⟨357, true, (286137/1000000)⟩, ⟨269, true, (35583/125000)⟩, ⟨258, true, (26323/62500)⟩, ⟨235, true, (317659/1000000)⟩, ⟨69, true, (59293/200000)⟩, ⟨78, true, (143113/500000)⟩, ⟨18, true, (32543/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [33, 19, 63], ⟨156, true, (59927/200000)⟩⟩, ⟨.polynomial 49, [74, 9], ⟨38, true, (32209/250000)⟩⟩, ⟨.polynomial 50, [75, 14], ⟨358, true, (64129/500000)⟩⟩, ⟨.polynomial 51, [94], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 52, [85], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 53, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [61, 83, 15, 28, 106, 20], ⟨26, true, (95889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 84, 16, 29, 17, 86, 77], ⟨468, true, (116837/1000000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (116837/1000000)⟩, ⟨26, true, (95889/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨156, true, (59927/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 9, 104, 44, 63], ⟨37, false, (248679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 10, 105, 45, 7, 61], ⟨78, false, (483687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 11, 106, 46, 41, 88], ⟨157, true, (109021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 12, 107, 47, 106, 8], ⟨578, true, (240169/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 27, 47, 109, 5, 99, 14], ⟨267, true, (5747/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 32, 33, 109, 107, 78, 74], ⟨179, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 30, 107, 23, 114, 18, 103], ⟨236, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [67, 3, 21, 111, 29, 52], ⟨27, true, (26321/250000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (26321/250000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (122469/1000000)⟩, ⟨267, true, (5747/50000)⟩, ⟨578, true, (240169/1000000)⟩, ⟨157, true, (109021/1000000)⟩, ⟨78, false, (483687/1000000)⟩, ⟨37, false, (248679/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [68, 4, 22, 112, 43, 108], ⟨79, true, (54591/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [69, 5, 23, 113, 73, 11, 96], ⟨347, false, (140073/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [70, 6, 24, 114, 73, 15], ⟨357, false, (24183/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 7, 25, 115, 73, 60], ⟨378, false, (210881/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [72, 8, 26, 116, 72], ⟨578, false, (497269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [72, 83, 114, 45, 115, 71], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [73, 84, 115, 46, 33, 93, 92], ⟨456, true, (60479/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 80, 6, 43, 34, 0, 92], ⟨457, true, (25159/200000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (25159/200000)⟩, ⟨456, true, (60479/500000)⟩, ⟨69, false, (1297/2000)⟩, ⟨578, false, (497269/1000000)⟩, ⟨378, false, (210881/500000)⟩, ⟨357, false, (24183/50000)⟩, ⟨347, false, (140073/250000)⟩, ⟨79, true, (54591/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (25159/200000)⟩, ⟨578, false, (497269/1000000)⟩, ⟨378, false, (210881/500000)⟩, ⟨357, false, (24183/50000)⟩, ⟨347, false, (140073/250000)⟩, ⟨27, true, (26321/250000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (122469/1000000)⟩, ⟨267, true, (5747/50000)⟩, ⟨157, true, (109021/1000000)⟩, ⟨78, false, (483687/1000000)⟩, ⟨37, false, (248679/500000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨156, true, (59927/200000)⟩, ⟨359, true, (312531/1000000)⟩, ⟨357, true, (286137/1000000)⟩, ⟨269, true, (35583/125000)⟩, ⟨258, true, (26323/62500)⟩, ⟨235, true, (317659/1000000)⟩, ⟨69, true, (59293/200000)⟩, ⟨78, true, (143113/500000)⟩, ⟨18, true, (32543/100000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨56, false, (293493/500000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨67, true, (50113/500000)⟩, ⟨789, true, (137887/1000000)⟩, ⟨137, true, (68871/500000)⟩, ⟨59, true, (108849/1000000)⟩, ⟨127, true, (100663/1000000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨179, false, (64740828741/200000000000)⟩, ⟨159, false, (17537877/50200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 40, 44, 49, 50, 51, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 82, 84, 86, 87, 89, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [10, 53, 80, 30, 26, 0, 61], ⟨456, true, (34241/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [11, 54, 81, 31, 84, 2], ⟨567, false, (57633/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [12, 55, 82, 32, 81, 33], ⟨689, true, (159949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [51, 0, 26, 83, 51], ⟨69, false, (311773/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 73, 80, 10, 79, 23, 4], ⟨567, true, (6301/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 17, 79, 81, 10, 89, 29], ⟨67, true, (61201/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 15, 40, 81, 82, 5, 65], ⟨467, true, (59657/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 4, 27, 81, 93, 32, 88], ⟨16, true, (168487/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (168487/1000000)⟩, ⟨467, true, (59657/500000)⟩, ⟨67, true, (61201/500000)⟩, ⟨567, true, (6301/50000)⟩, ⟨69, false, (311773/500000)⟩, ⟨689, true, (159949/1000000)⟩, ⟨567, false, (57633/200000)⟩, ⟨456, true, (34241/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [49, 67, 43, 77, 26, 68, 65], ⟨569, true, (162879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 2, 74, 78, 79, 41], ⟨136, true, (17257/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [50, 27, 0, 76, 81, 80], ⟨346, true, (93089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [51, 20, 43, 30, 98, 39, 97], ⟨27, true, (6189/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [52, 21, 44, 31, 52], ⟨157, false, (56577/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 8, 78, 79, 100, 41, 1], ⟨26, true, (136579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [17, 9, 79, 80, 81, 46], ⟨136, true, (15993/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [18, 10, 80, 81, 55, 2], ⟨156, false, (313227/500000)⟩⟩]
def state10 : List Endpoint := [⟨156, false, (313227/500000)⟩, ⟨136, true, (15993/100000)⟩, ⟨26, true, (136579/1000000)⟩, ⟨157, false, (56577/125000)⟩, ⟨27, true, (6189/50000)⟩, ⟨346, true, (93089/1000000)⟩, ⟨136, true, (17257/125000)⟩, ⟨569, true, (162879/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 1,9, false⟩, [19, 11, 81, 82, 54, 53, 52], ⟨169, false, (138517/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 70, 81, 82, 28, 67], ⟨36, false, (383057/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [20, 71, 82, 83, 103, 101, 100], ⟨56, true, (71609/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 72, 83, 84, 58, 20], ⟨568, false, (95069/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 76, 15, 29, 48, 106, 6], ⟨27, true, (6483/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 77, 16, 30, 43, 35, 27], ⟨237, true, (179271/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [5, 74, 29, 78, 103, 18], ⟨79, false, (398613/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,1, true⟩, [6, 75, 30, 79, 7, 80], ⟨157, false, (80109/200000)⟩⟩]
def state11 : List Endpoint := [⟨157, false, (80109/200000)⟩, ⟨79, false, (398613/1000000)⟩, ⟨237, true, (179271/1000000)⟩, ⟨27, true, (6483/50000)⟩, ⟨568, false, (95069/250000)⟩, ⟨56, true, (71609/200000)⟩, ⟨36, false, (383057/1000000)⟩, ⟨169, false, (138517/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 54, [3, 107, 99], ⟨25, true, (15783/50000)⟩⟩, ⟨.polynomial 55, [109, 108, 25], ⟨45, true, (62359/200000)⟩⟩, ⟨.polynomial 56, [18, 106, 81], ⟨18, true, (354487/1000000)⟩⟩, ⟨.polynomial 57, [21, 107, 80], ⟨78, true, (154201/500000)⟩⟩, ⟨.polynomial 58, [34, 104, 17], ⟨234, true, (151463/500000)⟩⟩, ⟨.polynomial 59, [7, 102, 91], ⟨239, true, (365271/1000000)⟩⟩, ⟨.polynomial 60, [38, 104, 83], ⟨278, true, (15047/50000)⟩⟩, ⟨.polynomial 61, [97, 96, 26], ⟨357, true, (15601/50000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (15601/50000)⟩, ⟨278, true, (15047/50000)⟩, ⟨239, true, (365271/1000000)⟩, ⟨234, true, (151463/500000)⟩, ⟨78, true, (154201/500000)⟩, ⟨18, true, (354487/1000000)⟩, ⟨45, true, (62359/200000)⟩, ⟨25, true, (15783/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (15601/50000)⟩, ⟨278, true, (15047/50000)⟩, ⟨239, true, (365271/1000000)⟩, ⟨234, true, (151463/500000)⟩, ⟨78, true, (154201/500000)⟩, ⟨18, true, (354487/1000000)⟩, ⟨45, true, (62359/200000)⟩, ⟨25, true, (15783/50000)⟩, ⟨157, false, (80109/200000)⟩, ⟨79, false, (398613/1000000)⟩, ⟨27, true, (6483/50000)⟩, ⟨568, false, (95069/250000)⟩, ⟨56, true, (71609/200000)⟩, ⟨36, false, (383057/1000000)⟩, ⟨136, true, (15993/100000)⟩, ⟨569, true, (162879/1000000)⟩, ⟨467, true, (59657/500000)⟩, ⟨69, false, (311773/500000)⟩, ⟨689, true, (159949/1000000)⟩, ⟨567, false, (57633/200000)⟩, ⟨456, true, (34241/250000)⟩, ⟨578, false, (497269/1000000)⟩, ⟨378, false, (210881/500000)⟩, ⟨357, false, (24183/50000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (122469/1000000)⟩, ⟨78, false, (483687/1000000)⟩, ⟨37, false, (248679/500000)⟩, ⟨468, true, (116837/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨258, true, (26323/62500)⟩, ⟨56, false, (293493/500000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨789, true, (137887/1000000)⟩, ⟨59, true, (108849/1000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 23, 25, 28, 29, 30, 31, 33, 34, 35, 38, 39, 42, 43, 44, 45, 46, 47, 48, 53, 59, 61, 63, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [63, 61, 15], ⟨359, true, (348879/1000000)⟩⟩, ⟨.polynomial 63, [58, 17, 56], ⟨146, true, (152657/500000)⟩⟩, ⟨.polynomial 64, [57, 27, 53], ⟨169, true, (308469/1000000)⟩⟩, ⟨.polynomial 65, [56, 28, 39], ⟨189, true, (88339/250000)⟩⟩, ⟨.polynomial 3, [86, 81, 11, 36, 54], ⟨28, true, (24007/200000)⟩⟩, ⟨.polynomial 4, [85, 9, 37, 83, 53], ⟨37, true, (257859/1000000)⟩⟩, ⟨.polynomial 5, [83, 82, 43, 11, 53], ⟨15, true, (117659/1000000)⟩⟩, ⟨.polynomial 6, [85, 81, 44, 11, 55], ⟨79, true, (1749/15625)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (1749/15625)⟩, ⟨15, true, (117659/1000000)⟩, ⟨37, true, (257859/1000000)⟩, ⟨28, true, (24007/200000)⟩, ⟨189, true, (88339/250000)⟩, ⟨169, true, (308469/1000000)⟩, ⟨146, true, (152657/500000)⟩, ⟨359, true, (348879/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [75, 22, 74, 71, 47], ⟨346, true, (24043/250000)⟩⟩, ⟨.polynomial 67, [16, 68, 15, 42, 57], ⟨245, true, (91657/500000)⟩⟩, ⟨.polynomial 12, [88, 41, 87, 10, 60], ⟨578, true, (260663/1000000)⟩⟩, ⟨.polynomial 68, [17, 67, 4, 69, 40], ⟨59, true, (3263/25000)⟩⟩, ⟨.polynomial 69, [75, 64, 74, 47, 31], ⟨368, true, (93433/1000000)⟩⟩, ⟨.polynomial 70, [7, 65, 17, 75, 35], ⟨67, true, (62431/500000)⟩⟩, ⟨.polynomial 71, [14, 66, 76, 3, 36], ⟨567, true, (63139/500000)⟩⟩, ⟨.polynomial 72, [29, 93, 70, 95, 77, 8, 49], ⟨137, true, (30787/200000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (30787/200000)⟩, ⟨567, true, (63139/500000)⟩, ⟨67, true, (62431/500000)⟩, ⟨368, true, (93433/1000000)⟩, ⟨59, true, (3263/25000)⟩, ⟨578, true, (260663/1000000)⟩, ⟨245, true, (91657/500000)⟩, ⟨346, true, (24043/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [68, 4, 34, 94, 67, 93, 50], ⟨789, true, (6239/40000)⟩⟩, ⟨.polynomial 74, [22, 86, 13, 27, 93, 18, 64], ⟨127, true, (24363/200000)⟩⟩, ⟨.polynomial 75, [8, 32, 38, 48, 89, 82, 58], ⟨256, true, (75341/500000)⟩⟩, ⟨.polynomial 24, [97, 6, 23, 82, 96, 81, 32], ⟨578, true, (5321/20000)⟩⟩, ⟨.polynomial 24, [98, 7, 24, 83, 97, 82, 41], ⟨36, true, (12809/62500)⟩⟩, ⟨.polynomial 76, [75, 15, 96, 5, 26, 83, 43], ⟨16, true, (168967/1000000)⟩⟩, ⟨.polynomial 25, [104, 42, 102, 93, 29, 13, 67], ⟨46, true, (71473/500000)⟩⟩, ⟨.polynomial 30, [26, 78, 95, 85, 53, 39, 63], ⟨267, true, (31749/250000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (31749/250000)⟩, ⟨46, true, (71473/500000)⟩, ⟨16, true, (168967/1000000)⟩, ⟨36, true, (12809/62500)⟩, ⟨578, true, (5321/20000)⟩, ⟨256, true, (75341/500000)⟩, ⟨127, true, (24363/200000)⟩, ⟨789, true, (6239/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [104, 76, 24, 99, 102, 11, 35], ⟨37, true, (268881/1000000)⟩⟩, ⟨.polynomial 31, [105, 77, 25, 100, 103, 12, 52], ⟨568, true, (12849/62500)⟩⟩, ⟨.polynomial 77, [89, 9, 87, 6, 25, 78, 48], ⟨569, true, (169987/1000000)⟩⟩, ⟨.polynomial 37, [4, 102, 55], ⟨48, true, (352783/1000000)⟩⟩, ⟨.polynomial 78, [76, 103, 2], ⟨56, false, (577911/1000000)⟩⟩, ⟨.polynomial 40, [7, 104, 83], ⟨18, true, (354967/1000000)⟩⟩, ⟨.polynomial 41, [16, 105, 82], ⟨78, true, (155431/500000)⟩⟩, ⟨.polynomial 42, [17, 23, 82], ⟨69, true, (164899/500000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (164899/500000)⟩, ⟨78, true, (155431/500000)⟩, ⟨18, true, (354967/1000000)⟩, ⟨56, false, (577911/1000000)⟩, ⟨48, true, (352783/1000000)⟩, ⟨569, true, (169987/1000000)⟩, ⟨568, true, (12849/62500)⟩, ⟨37, true, (268881/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨69, true, (164899/500000)⟩, ⟨78, true, (155431/500000)⟩, ⟨18, true, (354967/1000000)⟩, ⟨56, false, (577911/1000000)⟩, ⟨48, true, (352783/1000000)⟩, ⟨569, true, (169987/1000000)⟩, ⟨568, true, (12849/62500)⟩, ⟨37, true, (268881/1000000)⟩, ⟨267, true, (31749/250000)⟩, ⟨46, true, (71473/500000)⟩, ⟨36, true, (12809/62500)⟩, ⟨578, true, (5321/20000)⟩, ⟨256, true, (75341/500000)⟩, ⟨127, true, (24363/200000)⟩, ⟨789, true, (6239/40000)⟩, ⟨137, true, (30787/200000)⟩, ⟨567, true, (63139/500000)⟩, ⟨67, true, (62431/500000)⟩, ⟨368, true, (93433/1000000)⟩, ⟨59, true, (3263/25000)⟩, ⟨346, true, (24043/250000)⟩, ⟨15, true, (117659/1000000)⟩, ⟨28, true, (24007/200000)⟩, ⟨169, true, (308469/1000000)⟩, ⟨146, true, (152657/500000)⟩, ⟨239, true, (365271/1000000)⟩, ⟨45, true, (62359/200000)⟩, ⟨25, true, (15783/50000)⟩, ⟨157, false, (80109/200000)⟩, ⟨79, false, (398613/1000000)⟩, ⟨27, true, (6483/50000)⟩, ⟨56, true, (71609/200000)⟩, ⟨136, true, (15993/100000)⟩, ⟨467, true, (59657/500000)⟩, ⟨69, false, (311773/500000)⟩, ⟨456, true, (34241/250000)⟩, ⟨357, false, (24183/50000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨78, false, (483687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 27, 29, 30, 34, 38, 39, 40, 41, 42, 44, 46, 48, 49, 52, 55, 56, 58, 61, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 79, [37, 71, 20], ⟨234, true, (306009/1000000)⟩⟩, ⟨.polynomial 43, [38, 13, 65], ⟨235, true, (360519/1000000)⟩⟩, ⟨.polynomial 45, [10, 71, 54], ⟨269, true, (78249/250000)⟩⟩, ⟨.polynomial 80, [23, 66, 36], ⟨347, true, (154243/500000)⟩⟩, ⟨.polynomial 46, [68, 67, 20], ⟨357, true, (156139/500000)⟩⟩, ⟨.polynomial 47, [69, 67, 10], ⟨359, true, (355987/1000000)⟩⟩, ⟨.polynomial 81, [69, 24, 59], ⟨378, true, (279433/1000000)⟩⟩, ⟨.polynomial 49, [0, 45], ⟨38, true, (147313/1000000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (147313/1000000)⟩, ⟨378, true, (279433/1000000)⟩, ⟨359, true, (355987/1000000)⟩, ⟨357, true, (156139/500000)⟩, ⟨347, true, (154243/500000)⟩, ⟨269, true, (78249/250000)⟩, ⟨235, true, (360519/1000000)⟩, ⟨234, true, (306009/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [1, 44], ⟨358, true, (147321/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨123, true, (306009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 74, 41, 20, 14, 76, 70], ⟨468, true, (30141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [62, 6, 89, 18, 62], ⟨37, false, (471217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 7, 90, 19, 4, 61], ⟨78, false, (227793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 8, 91, 20, 17, 79, 73], ⟨478, true, (37111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 9, 92, 21, 35, 79], ⟨157, true, (28889/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [18, 31, 32, 93, 91, 72, 38], ⟨179, true, (63837/500000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (63837/500000)⟩, ⟨157, true, (28889/250000)⟩, ⟨478, true, (37111/200000)⟩, ⟨78, false, (227793/500000)⟩, ⟨37, false, (471217/1000000)⟩, ⟨468, true, (30141/250000)⟩, ⟨123, true, (306009/1000000)⟩, ⟨358, true, (147321/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [65, 27, 17, 94, 35, 90], ⟨79, true, (119927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 28, 18, 95, 68, 8], ⟨357, false, (457001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 29, 19, 96, 68, 58], ⟨378, false, (210707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [68, 30, 20, 97, 68], ⟨578, false, (472633/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 72, 3, 37, 46, 55, 79], ⟨457, true, (16761/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [8, 74, 96, 38, 50, 69], ⟨69, false, (300011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 75, 97, 39, 48, 1, 82], ⟨456, true, (2921/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [10, 76, 98, 40, 101, 3], ⟨567, false, (260689/1000000)⟩⟩]
def state19 : List Endpoint := [⟨567, false, (260689/1000000)⟩, ⟨456, true, (2921/20000)⟩, ⟨69, false, (300011/500000)⟩, ⟨457, true, (16761/125000)⟩, ⟨578, false, (472633/1000000)⟩, ⟨378, false, (210707/500000)⟩, ⟨357, false, (457001/1000000)⟩, ⟨79, true, (119927/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [11, 77, 99, 41, 98, 38], ⟨689, true, (173507/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 0, 25, 100, 107, 98, 50], ⟨236, true, (121889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [74, 1, 26, 101, 48, 94], ⟨268, true, (48699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 47, 98, 1, 97, 22, 6], ⟨567, true, (131487/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [74, 17, 1, 99, 55, 54, 105], ⟨56, true, (183179/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [75, 18, 2, 100, 59, 108, 30], ⟨67, true, (32599/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [75, 15, 43, 100, 101, 7, 54], ⟨467, true, (24949/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [74, 6, 28, 4, 112, 33, 107], ⟨16, true, (46637/250000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (46637/250000)⟩, ⟨467, true, (24949/200000)⟩, ⟨67, true, (32599/250000)⟩, ⟨56, true, (183179/500000)⟩, ⟨567, true, (131487/1000000)⟩, ⟨268, true, (48699/500000)⟩, ⟨236, true, (121889/1000000)⟩, ⟨689, true, (173507/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [74, 56, 64, 52, 26, 91, 89], ⟨569, true, (184607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [75, 91, 48, 29, 27, 92, 90], ⟨579, true, (15113/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [75, 19, 49, 29, 116, 61, 115], ⟨27, true, (16513/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [17, 7, 98, 99, 117, 62, 0], ⟨26, true, (146269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [18, 8, 99, 100, 24, 114], ⟨67, false, (130253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [19, 9, 100, 101, 102, 52], ⟨136, true, (34511/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [20, 10, 101, 102, 79, 66], ⟨156, false, (601271/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [20, 92, 57, 102, 27, 89], ⟨36, false, (46261/125000)⟩⟩]
def state21 : List Endpoint := [⟨36, false, (46261/125000)⟩, ⟨156, false, (601271/1000000)⟩, ⟨136, true, (34511/200000)⟩, ⟨67, false, (130253/500000)⟩, ⟨26, true, (146269/1000000)⟩, ⟨27, true, (16513/125000)⟩, ⟨579, true, (15113/125000)⟩, ⟨569, true, (184607/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨36, false, (46261/125000)⟩, ⟨156, false, (601271/1000000)⟩, ⟨136, true, (34511/200000)⟩, ⟨67, false, (130253/500000)⟩, ⟨26, true, (146269/1000000)⟩, ⟨579, true, (15113/125000)⟩, ⟨569, true, (184607/1000000)⟩, ⟨16, true, (46637/250000)⟩, ⟨467, true, (24949/200000)⟩, ⟨67, true, (32599/250000)⟩, ⟨56, true, (183179/500000)⟩, ⟨567, true, (131487/1000000)⟩, ⟨268, true, (48699/500000)⟩, ⟨236, true, (121889/1000000)⟩, ⟨567, false, (260689/1000000)⟩, ⟨456, true, (2921/20000)⟩, ⟨69, false, (300011/500000)⟩, ⟨457, true, (16761/125000)⟩, ⟨578, false, (472633/1000000)⟩, ⟨378, false, (210707/500000)⟩, ⟨357, false, (457001/1000000)⟩, ⟨179, true, (63837/500000)⟩, ⟨157, true, (28889/250000)⟩, ⟨478, true, (37111/200000)⟩, ⟨78, false, (227793/500000)⟩, ⟨37, false, (471217/1000000)⟩, ⟨468, true, (30141/250000)⟩, ⟨123, true, (306009/1000000)⟩, ⟨358, true, (147321/1000000)⟩, ⟨38, true, (147313/1000000)⟩, ⟨235, true, (360519/1000000)⟩, ⟨56, false, (577911/1000000)⟩, ⟨568, true, (12849/62500)⟩, ⟨267, true, (31749/250000)⟩, ⟨46, true, (71473/500000)⟩, ⟨36, true, (12809/62500)⟩, ⟨256, true, (75341/500000)⟩, ⟨789, true, (6239/40000)⟩, ⟨368, true, (93433/1000000)⟩, ⟨59, true, (3263/25000)⟩, ⟨346, true, (24043/250000)⟩, ⟨25, true, (15783/50000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 38, 43, 46, 48, 49, 50, 52, 54, 58, 59, 60, 67, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [19, 55, 38, 65, 43, 18], ⟨568, false, (366417/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 59, 12, 23, 42, 84, 5], ⟨27, true, (34419/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 60, 13, 24, 32, 29, 15], ⟨237, true, (99531/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [4, 61, 14, 25, 4], ⟨157, false, (23549/62500)⟩⟩, ⟨.polynomial 54, [2, 84, 76], ⟨25, true, (80919/250000)⟩⟩, ⟨.polynomial 55, [86, 85, 22], ⟨45, true, (40011/125000)⟩⟩, ⟨.polynomial 82, [40, 83, 32], ⟨48, true, (35651/100000)⟩⟩, ⟨.polynomial 56, [14, 84, 64], ⟨18, true, (93137/250000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (93137/250000)⟩, ⟨48, true, (35651/100000)⟩, ⟨45, true, (40011/125000)⟩, ⟨25, true, (80919/250000)⟩, ⟨157, false, (23549/62500)⟩, ⟨237, true, (99531/500000)⟩, ⟨27, true, (34419/250000)⟩, ⟨568, false, (366417/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 83, [24, 17, 62], ⟨79, false, (188313/500000)⟩⟩, ⟨.polynomial 57, [18, 86, 64], ⟨78, true, (79099/250000)⟩⟩, ⟨.polynomial 58, [23, 83, 50], ⟨234, true, (311061/1000000)⟩⟩, ⟨.polynomial 84, [24, 47, 77], ⟨235, true, (365571/1000000)⟩⟩, ⟨.polynomial 59, [9, 83, 75], ⟨239, true, (192531/500000)⟩⟩, ⟨.polynomial 85, [49, 25, 45], ⟨258, true, (14177/31250)⟩⟩, ⟨.polynomial 60, [47, 26, 69], ⟨278, true, (158697/500000)⟩⟩, ⟨.polynomial 61, [81, 80, 26], ⟨357, true, (317487/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (317487/1000000)⟩, ⟨278, true, (158697/500000)⟩, ⟨258, true, (14177/31250)⟩, ⟨239, true, (192531/500000)⟩, ⟨235, true, (365571/1000000)⟩, ⟨234, true, (311061/1000000)⟩, ⟨78, true, (79099/250000)⟩, ⟨79, false, (188313/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [82, 80, 22], ⟨359, true, (370607/1000000)⟩⟩, ⟨.polynomial 63, [77, 25, 75], ⟨146, true, (62149/200000)⟩⟩, ⟨.polynomial 86, [78, 41, 74], ⟨148, true, (74311/200000)⟩⟩, ⟨.polynomial 64, [77, 40, 73], ⟨169, true, (156837/500000)⟩⟩, ⟨.polynomial 65, [76, 41, 57], ⟨189, true, (376649/1000000)⟩⟩, ⟨.polynomial 3, [105, 100, 16, 50, 74], ⟨28, true, (128037/1000000)⟩⟩, ⟨.polynomial 5, [101, 100, 61, 14, 72], ⟨15, true, (129113/1000000)⟩⟩, ⟨.polynomial 6, [103, 99, 62, 13, 74], ⟨79, true, (120751/1000000)⟩⟩]
def state24 : List Endpoint := [⟨79, true, (120751/1000000)⟩, ⟨15, true, (129113/1000000)⟩, ⟨28, true, (128037/1000000)⟩, ⟨189, true, (376649/1000000)⟩, ⟨169, true, (156837/500000)⟩, ⟨148, true, (74311/200000)⟩, ⟨146, true, (62149/200000)⟩, ⟨359, true, (370607/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [19, 86, 18, 10, 75], ⟨245, true, (200017/1000000)⟩⟩, ⟨.polynomial 87, [107, 87, 19, 53, 76], ⟨345, true, (31859/250000)⟩⟩, ⟨.polynomial 68, [20, 85, 3, 87, 68], ⟨59, true, (136521/1000000)⟩⟩, ⟨.polynomial 69, [93, 82, 92, 59, 41], ⟨368, true, (53259/500000)⟩⟩, ⟨.polynomial 88, [18, 82, 4, 83, 31], ⟨789, true, (7803/50000)⟩⟩, ⟨.polynomial 89, [106, 0, 105, 84, 53], ⟨689, true, (6941/40000)⟩⟩, ⟨.polynomial 72, [32, 110, 88, 112, 95, 7, 61], ⟨137, true, (160227/1000000)⟩⟩, ⟨.polynomial 73, [86, 4, 1, 111, 85, 110, 62], ⟨789, true, (6463/40000)⟩⟩]
def state25 : List Endpoint := [⟨789, true, (6463/40000)⟩, ⟨137, true, (160227/1000000)⟩, ⟨689, true, (6941/40000)⟩, ⟨789, true, (7803/50000)⟩, ⟨368, true, (53259/500000)⟩, ⟨59, true, (136521/1000000)⟩, ⟨345, true, (31859/250000)⟩, ⟨245, true, (200017/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [24, 103, 11, 30, 110, 17, 82], ⟨127, true, (8273/62500)⟩⟩, ⟨.polynomial 75, [8, 35, 48, 60, 106, 100, 77], ⟨256, true, (41001/250000)⟩⟩, ⟨.polynomial 90, [28, 6, 96, 69, 27, 100, 85], ⟨346, true, (12309/125000)⟩⟩, ⟨.polynomial 24, [115, 7, 25, 101, 114, 100, 35], ⟨578, true, (280671/1000000)⟩⟩, ⟨.polynomial 24, [116, 8, 26, 102, 115, 101, 54], ⟨36, true, (8791/40000)⟩⟩, ⟨.polynomial 91, [32, 63, 116, 110, 15, 52, 83], ⟨46, true, (74051/500000)⟩⟩, ⟨.polynomial 92, [30, 43, 17, 118, 116, 2, 88], ⟨157, true, (60567/500000)⟩⟩, ⟨.polynomial 30, [28, 97, 113, 104, 66, 47, 83], ⟨267, true, (16679/125000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (16679/125000)⟩, ⟨157, true, (60567/500000)⟩, ⟨46, true, (74051/500000)⟩, ⟨36, true, (8791/40000)⟩, ⟨578, true, (280671/1000000)⟩, ⟨346, true, (12309/125000)⟩, ⟨256, true, (41001/250000)⟩, ⟨127, true, (8273/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨267, true, (16679/125000)⟩, ⟨157, true, (60567/500000)⟩, ⟨46, true, (74051/500000)⟩, ⟨36, true, (8791/40000)⟩, ⟨578, true, (280671/1000000)⟩, ⟨346, true, (12309/125000)⟩, ⟨256, true, (41001/250000)⟩, ⟨127, true, (8273/62500)⟩, ⟨789, true, (6463/40000)⟩, ⟨137, true, (160227/1000000)⟩, ⟨368, true, (53259/500000)⟩, ⟨59, true, (136521/1000000)⟩, ⟨345, true, (31859/250000)⟩, ⟨79, true, (120751/1000000)⟩, ⟨169, true, (156837/500000)⟩, ⟨148, true, (74311/200000)⟩, ⟨146, true, (62149/200000)⟩, ⟨359, true, (370607/1000000)⟩, ⟨357, true, (317487/1000000)⟩, ⟨239, true, (192531/500000)⟩, ⟨235, true, (365571/1000000)⟩, ⟨78, true, (79099/250000)⟩, ⟨79, false, (188313/500000)⟩, ⟨18, true, (93137/250000)⟩, ⟨45, true, (40011/125000)⟩, ⟨25, true, (80919/250000)⟩, ⟨157, false, (23549/62500)⟩, ⟨27, true, (34419/250000)⟩, ⟨568, false, (366417/1000000)⟩, ⟨136, true, (34511/200000)⟩, ⟨467, true, (24949/200000)⟩, ⟨67, true, (32599/250000)⟩, ⟨56, true, (183179/500000)⟩, ⟨567, true, (131487/1000000)⟩, ⟨236, true, (121889/1000000)⟩, ⟨456, true, (2921/20000)⟩, ⟨69, false, (300011/500000)⟩, ⟨357, false, (457001/1000000)⟩, ⟨78, false, (227793/500000)⟩, ⟨37, false, (471217/1000000)⟩, ⟨468, true, (30141/250000)⟩, ⟨568, true, (12849/62500)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 34, 35, 36, 38, 39, 42, 48, 49, 50, 51, 53, 55, 56, 60, 64, 65, 66, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 93, [84, 41, 20, 77, 25, 10, 53], ⟨268, true, (99937/1000000)⟩⟩, ⟨.polynomial 31, [83, 56, 19, 78, 81, 11, 29], ⟨37, true, (283759/1000000)⟩⟩, ⟨.polynomial 31, [84, 57, 20, 79, 82, 12, 41], ⟨568, true, (4413/20000)⟩⟩, ⟨.polynomial 35, [1, 83, 21], ⟨35, true, (347123/500000)⟩⟩, ⟨.polynomial 35, [57, 84, 22], ⟨37, false, (58251/125000)⟩⟩, ⟨.polynomial 37, [7, 82, 45], ⟨48, true, (180833/500000)⟩⟩, ⟨.polynomial 78, [57, 83, 3], ⟨56, false, (112569/200000)⟩⟩, ⟨.polynomial 39, [87, 58, 28], ⟨578, false, (467099/1000000)⟩⟩]
def state27 : List Endpoint := [⟨578, false, (467099/1000000)⟩, ⟨56, false, (112569/200000)⟩, ⟨48, true, (180833/500000)⟩, ⟨37, false, (58251/125000)⟩, ⟨35, true, (347123/500000)⟩, ⟨568, true, (4413/20000)⟩, ⟨37, true, (283759/1000000)⟩, ⟨268, true, (99937/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [39, 21, 62], ⟨69, true, (344147/1000000)⟩⟩, ⟨.polynomial 79, [43, 82, 14], ⟨234, true, (313361/1000000)⟩⟩, ⟨.polynomial 43, [44, 16, 76], ⟨235, true, (378893/1000000)⟩⟩, ⟨.polynomial 44, [17, 10, 8], ⟨258, true, (484591/1000000)⟩⟩, ⟨.polynomial 94, [12, 11, 67], ⟨278, true, (326369/1000000)⟩⟩, ⟨.polynomial 45, [13, 84, 67], ⟨269, true, (39929/125000)⟩⟩, ⟨.polynomial 80, [19, 79, 44], ⟨347, true, (316217/1000000)⟩⟩, ⟨.polynomial 81, [80, 25, 70], ⟨378, true, (146259/500000)⟩⟩]
def state28 : List Endpoint := [⟨378, true, (146259/500000)⟩, ⟨347, true, (316217/1000000)⟩, ⟨269, true, (39929/125000)⟩, ⟨278, true, (326369/1000000)⟩, ⟨258, true, (484591/1000000)⟩, ⟨235, true, (378893/1000000)⟩, ⟨234, true, (313361/1000000)⟩, ⟨69, true, (344147/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 48, [17, 49, 74], ⟨156, true, (345621/1000000)⟩⟩, ⟨.polynomial 49, [1, 55], ⟨38, true, (162247/1000000)⟩⟩, ⟨.polynomial 50, [2, 55], ⟨358, true, (80921/500000)⟩⟩, ⟨.polynomial 51, [9], ⟨123, true, (313361/1000000)⟩⟩, ⟨.polynomial 53, [32], ⟨135, false, (218141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [74, 87, 53, 24, 15, 89, 83], ⟨468, true, (60753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 40, 102, 20, 4, 73], ⟨78, false, (56099/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 56, 54, 103, 101, 82, 37], ⟨179, true, (64731/500000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (64731/500000)⟩, ⟨78, false, (56099/125000)⟩, ⟨468, true, (60753/500000)⟩, ⟨135, false, (218141/250000)⟩, ⟨123, true, (313361/1000000)⟩, ⟨358, true, (80921/500000)⟩, ⟨38, true, (162247/1000000)⟩, ⟨156, true, (345621/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [75, 28, 45, 104, 35, 100], ⟨79, true, (122917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [76, 29, 46, 105, 78, 6], ⟨357, false, (224963/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [77, 30, 47, 106, 78, 69], ⟨378, false, (52667/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [63, 81, 2, 58, 51, 62, 88], ⟨457, true, (17383/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 83, 105, 59, 50, 78], ⟨69, false, (591281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 84, 106, 60, 53, 1, 91], ⟨456, true, (149603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [7, 85, 107, 61, 110, 22], ⟨567, false, (254241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 86, 108, 62, 107, 39], ⟨689, true, (88647/500000)⟩⟩]
def state30 : List Endpoint := [⟨689, true, (88647/500000)⟩, ⟨567, false, (254241/1000000)⟩, ⟨456, true, (149603/1000000)⟩, ⟨69, false, (591281/1000000)⟩, ⟨457, true, (17383/125000)⟩, ⟨378, false, (52667/125000)⟩, ⟨357, false, (224963/500000)⟩, ⟨79, true, (122917/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [82, 0, 23, 109, 116, 107, 51], ⟨236, true, (123989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [82, 38, 106, 0, 105, 51, 5], ⟨567, true, (66643/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [82, 12, 33, 107, 61, 115, 55], ⟨67, true, (4147/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [82, 36, 42, 107, 108, 5, 51], ⟨467, true, (25321/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [81, 4, 22, 35, 119, 59, 114], ⟨16, true, (194879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [82, 45, 108, 24, 120, 60, 115], ⟨17, true, (122661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [82, 54, 67, 43, 55, 99, 97], ⟨569, true, (9571/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [83, 99, 48, 24, 56, 100, 98], ⟨579, true, (24491/200000)⟩⟩]
def state31 : List Endpoint := [⟨579, true, (24491/200000)⟩, ⟨569, true, (9571/50000)⟩, ⟨17, true, (122661/1000000)⟩, ⟨16, true, (194879/1000000)⟩, ⟨467, true, (25321/200000)⟩, ⟨67, true, (4147/31250)⟩, ⟨567, true, (66643/500000)⟩, ⟨236, true, (123989/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨579, true, (24491/200000)⟩, ⟨569, true, (9571/50000)⟩, ⟨17, true, (122661/1000000)⟩, ⟨16, true, (194879/1000000)⟩, ⟨467, true, (25321/200000)⟩, ⟨67, true, (4147/31250)⟩, ⟨567, true, (66643/500000)⟩, ⟨236, true, (123989/1000000)⟩, ⟨567, false, (254241/1000000)⟩, ⟨456, true, (149603/1000000)⟩, ⟨69, false, (591281/1000000)⟩, ⟨457, true, (17383/125000)⟩, ⟨378, false, (52667/125000)⟩, ⟨357, false, (224963/500000)⟩, ⟨179, true, (64731/500000)⟩, ⟨78, false, (56099/125000)⟩, ⟨135, false, (218141/250000)⟩, ⟨123, true, (313361/1000000)⟩, ⟨358, true, (80921/500000)⟩, ⟨38, true, (162247/1000000)⟩, ⟨156, true, (345621/1000000)⟩, ⟨278, true, (326369/1000000)⟩, ⟨258, true, (484591/1000000)⟩, ⟨235, true, (378893/1000000)⟩, ⟨578, false, (467099/1000000)⟩, ⟨56, false, (112569/200000)⟩, ⟨37, false, (58251/125000)⟩, ⟨35, true, (347123/500000)⟩, ⟨568, true, (4413/20000)⟩, ⟨37, true, (283759/1000000)⟩, ⟨157, true, (60567/500000)⟩, ⟨46, true, (74051/500000)⟩, ⟨36, true, (8791/40000)⟩, ⟨256, true, (41001/250000)⟩, ⟨789, true, (6463/40000)⟩, ⟨137, true, (160227/1000000)⟩, ⟨368, true, (53259/500000)⟩, ⟨59, true, (136521/1000000)⟩, ⟨345, true, (31859/250000)⟩, ⟨148, true, (74311/200000)⟩, ⟨357, true, (317487/1000000)⟩, ⟨25, true, (80919/250000)⟩, ⟨157, false, (23549/62500)⟩, ⟨27, true, (34419/250000)⟩, ⟨136, true, (34511/200000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 27, 28, 29, 32, 33, 35, 36, 37, 38, 41, 42, 43, 46, 48, 49, 50, 51, 52, 55, 58, 65, 66, 67, 69, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [16, 20, 44, 68, 38, 71], ⟨346, true, (99169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 21, 45, 69, 71, 65, 40], ⟨468, true, (122689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 32, 37, 42, 72, 66, 41], ⟨478, true, (194353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 9, 70, 71, 88, 44, 46], ⟨26, true, (29983/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [17, 10, 71, 72, 30, 86], ⟨67, false, (254137/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 11, 72, 73, 74, 40], ⟨136, true, (176569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 12, 73, 74, 22, 48], ⟨156, false, (589727/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 64, 43, 74, 33, 61], ⟨36, false, (23037/62500)⟩⟩]
def state32 : List Endpoint := [⟨36, false, (23037/62500)⟩, ⟨156, false, (589727/1000000)⟩, ⟨136, true, (176569/1000000)⟩, ⟨67, false, (254137/1000000)⟩, ⟨26, true, (29983/200000)⟩, ⟨478, true, (194353/1000000)⟩, ⟨468, true, (122689/1000000)⟩, ⟨346, true, (99169/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [20, 65, 44, 75, 54, 32], ⟨568, false, (363307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [2, 69, 15, 39, 50, 93, 5], ⟨27, true, (35267/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 70, 16, 40, 33, 27, 17], ⟨237, true, (206987/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [4, 71, 17, 41, 4], ⟨157, false, (363441/1000000)⟩⟩, ⟨.polynomial 54, [2, 94, 86], ⟨25, true, (81767/250000)⟩⟩, ⟨.polynomial 55, [96, 95, 24], ⟨45, true, (40633/125000)⟩⟩, ⟨.polynomial 82, [45, 93, 12], ⟨48, true, (363791/1000000)⟩⟩, ⟨.polynomial 56, [18, 94, 74], ⟨18, true, (380879/1000000)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (380879/1000000)⟩, ⟨48, true, (363791/1000000)⟩, ⟨45, true, (40633/125000)⟩, ⟨25, true, (81767/250000)⟩, ⟨157, false, (363441/1000000)⟩, ⟨237, true, (206987/1000000)⟩, ⟨27, true, (35267/250000)⟩, ⟨568, false, (363307/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [21, 95, 73], ⟨78, true, (19919/62500)⟩⟩, ⟨.polynomial 58, [24, 92, 16], ⟨234, true, (158079/500000)⟩⟩, ⟨.polynomial 84, [25, 51, 86], ⟨235, true, (380993/1000000)⟩⟩, ⟨.polynomial 59, [8, 92, 84], ⟨239, true, (392987/1000000)⟩⟩, ⟨.polynomial 61, [88, 87, 26], ⟨357, true, (159643/500000)⟩⟩, ⟨.polynomial 62, [89, 87, 22], ⟨359, true, (18871/50000)⟩⟩, ⟨.polynomial 95, [57, 87, 36], ⟨139, true, (382689/1000000)⟩⟩, ⟨.polynomial 63, [85, 27, 83], ⟨146, true, (62521/200000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (62521/200000)⟩, ⟨139, true, (382689/1000000)⟩, ⟨359, true, (18871/50000)⟩, ⟨357, true, (159643/500000)⟩, ⟨239, true, (392987/1000000)⟩, ⟨235, true, (380993/1000000)⟩, ⟨234, true, (158079/500000)⟩, ⟨78, true, (19919/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [86, 21, 82], ⟨148, true, (380353/1000000)⟩⟩, ⟨.polynomial 64, [85, 39, 81], ⟨169, true, (157731/500000)⟩⟩, ⟨.polynomial 65, [84, 40, 60], ⟨189, true, (384037/1000000)⟩⟩, ⟨.polynomial 3, [112, 108, 14, 46, 82], ⟨28, true, (134179/1000000)⟩⟩, ⟨.polynomial 5, [109, 108, 65, 12, 80], ⟨15, true, (132961/1000000)⟩⟩, ⟨.polynomial 6, [111, 107, 66, 12, 82], ⟨79, true, (123277/1000000)⟩⟩, ⟨.polynomial 67, [17, 94, 16, 52, 83], ⟨245, true, (107211/500000)⟩⟩, ⟨.polynomial 87, [58, 95, 17, 49, 84], ⟨345, true, (33421/250000)⟩⟩]
def state35 : List Endpoint := [⟨345, true, (33421/250000)⟩, ⟨245, true, (107211/500000)⟩, ⟨79, true, (123277/1000000)⟩, ⟨15, true, (132961/1000000)⟩, ⟨28, true, (134179/1000000)⟩, ⟨189, true, (384037/1000000)⟩, ⟨169, true, (157731/500000)⟩, ⟨148, true, (380353/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [18, 93, 3, 95, 77], ⟨59, true, (139203/1000000)⟩⟩, ⟨.polynomial 69, [101, 90, 100, 61, 41], ⟨368, true, (114731/1000000)⟩⟩, ⟨.polynomial 70, [63, 91, 17, 101, 46], ⟨67, true, (132979/1000000)⟩⟩, ⟨.polynomial 88, [18, 91, 5, 92, 30], ⟨789, true, (8087/50000)⟩⟩, ⟨.polynomial 89, [115, 0, 114, 93, 51], ⟨689, true, (11083/62500)⟩⟩, ⟨.polynomial 72, [31, 119, 97, 64, 104, 8, 62], ⟨137, true, (33171/200000)⟩⟩, ⟨.polynomial 73, [95, 5, 1, 120, 94, 119, 63], ⟨789, true, (41743/250000)⟩⟩, ⟨.polynomial 96, [100, 68, 16, 121, 17, 41, 55], ⟨79, true, (124087/1000000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (124087/1000000)⟩, ⟨789, true, (41743/250000)⟩, ⟨137, true, (33171/200000)⟩, ⟨689, true, (11083/62500)⟩, ⟨789, true, (8087/50000)⟩, ⟨67, true, (132979/1000000)⟩, ⟨368, true, (114731/1000000)⟩, ⟨59, true, (139203/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (124087/1000000)⟩, ⟨789, true, (41743/250000)⟩, ⟨137, true, (33171/200000)⟩, ⟨67, true, (132979/1000000)⟩, ⟨368, true, (114731/1000000)⟩, ⟨59, true, (139203/1000000)⟩, ⟨345, true, (33421/250000)⟩, ⟨245, true, (107211/500000)⟩, ⟨28, true, (134179/1000000)⟩, ⟨189, true, (384037/1000000)⟩, ⟨169, true, (157731/500000)⟩, ⟨148, true, (380353/1000000)⟩, ⟨146, true, (62521/200000)⟩, ⟨359, true, (18871/50000)⟩, ⟨357, true, (159643/500000)⟩, ⟨239, true, (392987/1000000)⟩, ⟨235, true, (380993/1000000)⟩, ⟨234, true, (158079/500000)⟩, ⟨78, true, (19919/62500)⟩, ⟨18, true, (380879/1000000)⟩, ⟨48, true, (363791/1000000)⟩, ⟨45, true, (40633/125000)⟩, ⟨25, true, (81767/250000)⟩, ⟨157, false, (363441/1000000)⟩, ⟨27, true, (35267/250000)⟩, ⟨568, false, (363307/1000000)⟩, ⟨36, false, (23037/62500)⟩, ⟨136, true, (176569/1000000)⟩, ⟨468, true, (122689/1000000)⟩, ⟨579, true, (24491/200000)⟩, ⟨467, true, (25321/200000)⟩, ⟨567, true, (66643/500000)⟩, ⟨236, true, (123989/1000000)⟩, ⟨456, true, (149603/1000000)⟩, ⟨69, false, (591281/1000000)⟩, ⟨357, false, (224963/500000)⟩, ⟨78, false, (56099/125000)⟩, ⟨123, true, (313361/1000000)⟩, ⟨278, true, (326369/1000000)⟩, ⟨578, false, (467099/1000000)⟩, ⟨37, false, (58251/125000)⟩, ⟨35, true, (347123/500000)⟩, ⟨568, true, (4413/20000)⟩, ⟨36, true, (8791/40000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 38, 40, 44, 46, 47, 49, 50, 53, 55, 57, 61, 64, 66, 67, 68, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [19, 72, 9, 24, 79, 38, 51], ⟨127, true, (136851/1000000)⟩⟩, ⟨.polynomial 75, [8, 28, 34, 38, 75, 69, 47], ⟨256, true, (170317/1000000)⟩⟩, ⟨.polynomial 90, [23, 6, 65, 45, 22, 69, 54], ⟨346, true, (104469/1000000)⟩⟩, ⟨.polynomial 24, [84, 7, 21, 70, 83, 69, 29], ⟨578, true, (17779/62500)⟩⟩, ⟨.polynomial 24, [85, 8, 22, 71, 84, 70, 43], ⟨36, true, (224473/1000000)⟩⟩, ⟨.polynomial 91, [27, 33, 85, 79, 13, 38, 53], ⟨46, true, (2361/15625)⟩⟩, ⟨.polynomial 92, [25, 35, 15, 87, 85, 2, 57], ⟨157, true, (124143/1000000)⟩⟩, ⟨.polynomial 30, [24, 66, 82, 73, 44, 37, 53], ⟨267, true, (33921/250000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (33921/250000)⟩, ⟨157, true, (124143/1000000)⟩, ⟨46, true, (2361/15625)⟩, ⟨36, true, (224473/1000000)⟩, ⟨578, true, (17779/62500)⟩, ⟨346, true, (104469/1000000)⟩, ⟨256, true, (170317/1000000)⟩, ⟨127, true, (136851/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 93, [92, 50, 24, 86, 30, 12, 62], ⟨268, true, (106649/1000000)⟩⟩, ⟨.polynomial 31, [50, 65, 23, 87, 90, 13, 34], ⟨37, true, (144407/500000)⟩⟩, ⟨.polynomial 31, [51, 66, 24, 88, 91, 14, 50], ⟨568, true, (56291/250000)⟩⟩, ⟨.polynomial 97, [6, 5, 8], ⟨34, true, (240023/500000)⟩⟩, ⟨.polynomial 35, [2, 93, 26], ⟨35, true, (7011/10000)⟩⟩, ⟨.polynomial 35, [67, 94, 27], ⟨37, false, (464209/1000000)⟩⟩, ⟨.polynomial 78, [66, 92, 3], ⟨56, false, (558331/1000000)⟩⟩, ⟨.polynomial 41, [18, 93, 71], ⟨78, true, (318979/1000000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (318979/1000000)⟩, ⟨56, false, (558331/1000000)⟩, ⟨37, false, (464209/1000000)⟩, ⟨35, true, (7011/10000)⟩, ⟨34, true, (240023/500000)⟩, ⟨568, true, (56291/250000)⟩, ⟨37, true, (144407/500000)⟩, ⟨268, true, (106649/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [19, 50, 71], ⟨79, false, (182651/500000)⟩⟩, ⟨.polynomial 42, [20, 17, 72], ⟨69, true, (175033/500000)⟩⟩, ⟨.polynomial 79, [50, 92, 15], ⟨234, true, (160729/500000)⟩⟩, ⟨.polynomial 43, [51, 17, 86], ⟨235, true, (193653/500000)⟩⟩, ⟨.polynomial 44, [18, 11, 9], ⟨258, true, (50213/100000)⟩⟩, ⟨.polynomial 94, [13, 12, 77], ⟨278, true, (335333/1000000)⟩⟩, ⟨.polynomial 45, [14, 94, 77], ⟨269, true, (80421/250000)⟩⟩, ⟨.polynomial 80, [20, 89, 53], ⟨347, true, (162037/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (162037/500000)⟩, ⟨269, true, (80421/250000)⟩, ⟨278, true, (335333/1000000)⟩, ⟨258, true, (50213/100000)⟩, ⟨235, true, (193653/500000)⟩, ⟨234, true, (160729/500000)⟩, ⟨69, true, (175033/500000)⟩, ⟨79, false, (182651/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 81, [90, 28, 80], ⟨378, true, (300731/1000000)⟩⟩, ⟨.polynomial 48, [18, 56, 84], ⟨156, true, (350429/1000000)⟩⟩, ⟨.polynomial 49, [1, 62], ⟨38, true, (168799/1000000)⟩⟩, ⟨.polynomial 50, [2, 62], ⟨358, true, (84233/500000)⟩⟩, ⟨.polynomial 51, [9], ⟨123, true, (160729/500000)⟩⟩, ⟨.polynomial 53, [35], ⟨135, false, (216579/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [84, 44, 111, 20, 3, 82], ⟨78, false, (223149/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 62, 34, 112, 110, 91, 41], ⟨179, true, (26011/200000)⟩⟩]
def state40 : List Endpoint := [⟨179, true, (26011/200000)⟩, ⟨78, false, (223149/500000)⟩, ⟨135, false, (216579/250000)⟩, ⟨123, true, (160729/500000)⟩, ⟨358, true, (84233/500000)⟩, ⟨38, true, (168799/1000000)⟩, ⟨156, true, (350429/1000000)⟩, ⟨378, true, (300731/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [84, 28, 16, 113, 37, 109], ⟨79, true, (15537/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [85, 29, 17, 114, 87, 5], ⟨357, false, (446641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [86, 30, 18, 115, 87, 79], ⟨378, false, (4213/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [87, 31, 19, 116, 87], ⟨578, false, (116129/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [70, 91, 3, 39, 57, 69, 98], ⟨457, true, (141399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 93, 115, 40, 20, 88], ⟨69, false, (587327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 94, 116, 41, 59, 1, 101], ⟨456, true, (151443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [8, 95, 117, 42, 120, 3], ⟨567, false, (50309/200000)⟩⟩]
def state41 : List Endpoint := [⟨567, false, (50309/200000)⟩, ⟨456, true, (151443/1000000)⟩, ⟨69, false, (587327/1000000)⟩, ⟨457, true, (141399/1000000)⟩, ⟨578, false, (116129/250000)⟩, ⟨378, false, (4213/10000)⟩, ⟨357, false, (446641/1000000)⟩, ⟨79, true, (15537/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨567, false, (50309/200000)⟩, ⟨456, true, (151443/1000000)⟩, ⟨69, false, (587327/1000000)⟩, ⟨457, true, (141399/1000000)⟩, ⟨578, false, (116129/250000)⟩, ⟨378, false, (4213/10000)⟩, ⟨357, false, (446641/1000000)⟩, ⟨179, true, (26011/200000)⟩, ⟨78, false, (223149/500000)⟩, ⟨135, false, (216579/250000)⟩, ⟨123, true, (160729/500000)⟩, ⟨358, true, (84233/500000)⟩, ⟨156, true, (350429/1000000)⟩, ⟨347, true, (162037/500000)⟩, ⟨269, true, (80421/250000)⟩, ⟨278, true, (335333/1000000)⟩, ⟨258, true, (50213/100000)⟩, ⟨235, true, (193653/500000)⟩, ⟨69, true, (175033/500000)⟩, ⟨78, true, (318979/1000000)⟩, ⟨56, false, (558331/1000000)⟩, ⟨37, false, (464209/1000000)⟩, ⟨35, true, (7011/10000)⟩, ⟨34, true, (240023/500000)⟩, ⟨568, true, (56291/250000)⟩, ⟨37, true, (144407/500000)⟩, ⟨268, true, (106649/1000000)⟩, ⟨157, true, (124143/1000000)⟩, ⟨46, true, (2361/15625)⟩, ⟨36, true, (224473/1000000)⟩, ⟨346, true, (104469/1000000)⟩, ⟨256, true, (170317/1000000)⟩, ⟨127, true, (136851/1000000)⟩, ⟨789, true, (41743/250000)⟩, ⟨137, true, (33171/200000)⟩, ⟨67, true, (132979/1000000)⟩, ⟨368, true, (114731/1000000)⟩, ⟨59, true, (139203/1000000)⟩, ⟨148, true, (380353/1000000)⟩, ⟨146, true, (62521/200000)⟩, ⟨359, true, (18871/50000)⟩, ⟨357, true, (159643/500000)⟩, ⟨239, true, (392987/1000000)⟩, ⟨18, true, (380879/1000000)⟩, ⟨45, true, (40633/125000)⟩, ⟨25, true, (81767/250000)⟩, ⟨157, false, (363441/1000000)⟩, ⟨27, true, (35267/250000)⟩, ⟨136, true, (176569/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 51, 52, 53, 54, 55, 59, 61, 62, 63, 64, 67, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 61, 83, 35, 82, 33], ⟨689, true, (17941/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 0, 19, 84, 89, 82, 43], ⟨236, true, (124829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 32, 81, 0, 47, 24, 46], ⟨56, true, (5912/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 33, 82, 1, 81, 44, 6], ⟨567, true, (3351/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 31, 36, 82, 83, 5, 43], ⟨467, true, (127427/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 4, 19, 31, 92, 48, 89], ⟨16, true, (39731/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 39, 83, 21, 93, 49, 90], ⟨17, true, (24709/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [58, 46, 55, 37, 47, 74, 72], ⟨569, true, (194439/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (194439/1000000)⟩, ⟨17, true, (24709/200000)⟩, ⟨16, true, (39731/200000)⟩, ⟨467, true, (127427/1000000)⟩, ⟨567, true, (3351/25000)⟩, ⟨56, true, (5912/15625)⟩, ⟨236, true, (124829/1000000)⟩, ⟨689, true, (17941/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 74, 42, 21, 48, 75, 73], ⟨579, true, (61589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 21, 57, 81, 83, 77, 47], ⟨468, true, (123847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 37, 44, 51, 84, 78, 48], ⟨478, true, (39781/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [17, 7, 82, 83, 99, 56, 58], ⟨26, true, (75873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 8, 83, 84, 85, 46], ⟨136, true, (179039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 9, 84, 85, 22, 59], ⟨156, false, (290611/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 75, 50, 85, 35, 72], ⟨36, false, (367891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 76, 51, 86, 40, 34], ⟨67, true, (134167/1000000)⟩⟩]
def state43 : List Endpoint := [⟨67, true, (134167/1000000)⟩, ⟨36, false, (367891/1000000)⟩, ⟨156, false, (290611/500000)⟩, ⟨136, true, (179039/1000000)⟩, ⟨26, true, (75873/500000)⟩, ⟨478, true, (39781/200000)⟩, ⟨468, true, (123847/1000000)⟩, ⟨579, true, (61589/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 77, 52, 87, 66, 20], ⟨568, false, (72371/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 81, 13, 44, 62, 104, 5], ⟨27, true, (143/1000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 82, 14, 45, 35, 28, 16], ⟨237, true, (212173/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [5, 83, 15, 46, 5], ⟨157, false, (177091/500000)⟩⟩, ⟨.polynomial 54, [2, 105, 98], ⟨25, true, (329/1000)⟩⟩, ⟨.polynomial 55, [107, 106, 24], ⟨45, true, (327399/1000000)⟩⟩, ⟨.polynomial 82, [50, 105, 12], ⟨48, true, (367951/1000000)⟩⟩, ⟨.polynomial 98, [20, 106, 47], ⟨58, true, (174133/250000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (174133/250000)⟩, ⟨48, true, (367951/1000000)⟩, ⟨45, true, (327399/1000000)⟩, ⟨25, true, (329/1000)⟩, ⟨157, false, (177091/500000)⟩, ⟨237, true, (212173/1000000)⟩, ⟨27, true, (143/1000)⟩, ⟨568, false, (72371/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [18, 107, 87], ⟨18, true, (76931/200000)⟩⟩, ⟨.polynomial 57, [9, 108, 86], ⟨78, true, (320167/1000000)⟩⟩, ⟨.polynomial 58, [24, 105, 56], ⟨234, true, (161149/500000)⟩⟩, ⟨.polynomial 84, [25, 58, 99], ⟨235, true, (194073/500000)⟩⟩, ⟨.polynomial 59, [9, 105, 97], ⟨239, true, (398173/1000000)⟩⟩, ⟨.polynomial 61, [101, 100, 25], ⟨357, true, (8001/25000)⟩⟩, ⟨.polynomial 62, [102, 100, 22], ⟨359, true, (380439/1000000)⟩⟩, ⟨.polynomial 95, [65, 100, 38], ⟨139, true, (38891/100000)⟩⟩]
def state45 : List Endpoint := [⟨139, true, (38891/100000)⟩, ⟨359, true, (380439/1000000)⟩, ⟨357, true, (8001/25000)⟩, ⟨239, true, (398173/1000000)⟩, ⟨235, true, (194073/500000)⟩, ⟨234, true, (161149/500000)⟩, ⟨78, true, (320167/1000000)⟩, ⟨18, true, (76931/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨139, true, (38891/100000)⟩, ⟨359, true, (380439/1000000)⟩, ⟨357, true, (8001/25000)⟩, ⟨239, true, (398173/1000000)⟩, ⟨235, true, (194073/500000)⟩, ⟨234, true, (161149/500000)⟩, ⟨78, true, (320167/1000000)⟩, ⟨18, true, (76931/200000)⟩, ⟨58, true, (174133/250000)⟩, ⟨48, true, (367951/1000000)⟩, ⟨45, true, (327399/1000000)⟩, ⟨25, true, (329/1000)⟩, ⟨157, false, (177091/500000)⟩, ⟨237, true, (212173/1000000)⟩, ⟨27, true, (143/1000)⟩, ⟨568, false, (72371/200000)⟩, ⟨36, false, (367891/1000000)⟩, ⟨136, true, (179039/1000000)⟩, ⟨26, true, (75873/500000)⟩, ⟨478, true, (39781/200000)⟩, ⟨579, true, (61589/500000)⟩, ⟨17, true, (24709/200000)⟩, ⟨467, true, (127427/1000000)⟩, ⟨567, true, (3351/25000)⟩, ⟨689, true, (17941/100000)⟩, ⟨567, false, (50309/200000)⟩, ⟨456, true, (151443/1000000)⟩, ⟨69, false, (587327/1000000)⟩, ⟨578, false, (116129/250000)⟩, ⟨378, false, (4213/10000)⟩, ⟨357, false, (446641/1000000)⟩, ⟨179, true, (26011/200000)⟩, ⟨78, false, (223149/500000)⟩, ⟨135, false, (216579/250000)⟩, ⟨123, true, (160729/500000)⟩, ⟨358, true, (84233/500000)⟩, ⟨278, true, (335333/1000000)⟩, ⟨258, true, (50213/100000)⟩, ⟨56, false, (558331/1000000)⟩, ⟨37, false, (464209/1000000)⟩, ⟨35, true, (7011/10000)⟩, ⟨34, true, (240023/500000)⟩, ⟨568, true, (56291/250000)⟩, ⟨37, true, (144407/500000)⟩, ⟨36, true, (224473/1000000)⟩, ⟨789, true, (41743/250000)⟩, ⟨59, true, (139203/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 27, 28, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 52, 53, 54, 55, 56, 57, 61, 65, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [64, 22, 62], ⟨146, true, (313427/1000000)⟩⟩, ⟨.polynomial 86, [65, 20, 61], ⟨148, true, (76981/200000)⟩⟩, ⟨.polynomial 64, [64, 33, 60], ⟨169, true, (63211/200000)⟩⟩, ⟨.polynomial 65, [63, 34, 48], ⟨189, true, (390027/1000000)⟩⟩, ⟨.polynomial 99, [90, 14, 15, 45, 61], ⟨24, true, (13433/62500)⟩⟩, ⟨.polynomial 5, [13, 87, 51, 12, 59], ⟨15, true, (26999/200000)⟩⟩, ⟨.polynomial 100, [10, 75, 19, 76, 36], ⟨236, true, (62499/500000)⟩⟩, ⟨.polynomial 67, [18, 73, 17, 44, 62], ⟨245, true, (22247/100000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (22247/100000)⟩, ⟨236, true, (62499/500000)⟩, ⟨15, true, (26999/200000)⟩, ⟨24, true, (13433/62500)⟩, ⟨189, true, (390027/1000000)⟩, ⟨169, true, (63211/200000)⟩, ⟨148, true, (76981/200000)⟩, ⟨146, true, (313427/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 87, [48, 74, 18, 43, 63], ⟨345, true, (137317/1000000)⟩⟩, ⟨.polynomial 68, [19, 72, 3, 74, 56], ⟨59, true, (140531/1000000)⟩⟩, ⟨.polynomial 69, [80, 69, 79, 52, 35], ⟨368, true, (11763/100000)⟩⟩, ⟨.polynomial 70, [54, 70, 17, 80, 40], ⟨67, true, (134429/1000000)⟩⟩, ⟨.polynomial 72, [29, 95, 74, 52, 81, 6, 50], ⟨137, true, (2642/15625)⟩⟩, ⟨.polynomial 73, [72, 3, 37, 96, 71, 21, 51], ⟨789, true, (169311/1000000)⟩⟩, ⟨.polynomial 96, [77, 57, 14, 97, 15, 35, 47], ⟨79, true, (3969/31250)⟩⟩, ⟨.polynomial 74, [22, 90, 11, 29, 97, 51, 69], ⟨127, true, (70013/500000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (70013/500000)⟩, ⟨79, true, (3969/31250)⟩, ⟨789, true, (169311/1000000)⟩, ⟨137, true, (2642/15625)⟩, ⟨67, true, (134429/1000000)⟩, ⟨368, true, (11763/100000)⟩, ⟨59, true, (140531/1000000)⟩, ⟨345, true, (137317/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [8, 33, 42, 50, 93, 87, 65], ⟨256, true, (87311/500000)⟩⟩, ⟨.polynomial 90, [27, 6, 83, 61, 26, 87, 72], ⟨346, true, (106797/1000000)⟩⟩, ⟨.polynomial 24, [101, 7, 24, 88, 26, 87, 34], ⟨578, true, (286749/1000000)⟩⟩, ⟨.polynomial 24, [102, 8, 25, 89, 27, 88, 47], ⟨36, true, (113551/500000)⟩⟩, ⟨.polynomial 92, [27, 40, 16, 103, 102, 1, 74], ⟨157, true, (62933/500000)⟩⟩, ⟨.polynomial 101, [16, 63, 98, 29, 39, 87, 72], ⟨46, true, (154181/1000000)⟩⟩, ⟨.polynomial 30, [27, 84, 100, 91, 56, 44, 71], ⟨267, true, (137807/1000000)⟩⟩, ⟨.polynomial 93, [109, 65, 27, 104, 34, 12, 80], ⟨268, true, (27307/250000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (27307/250000)⟩, ⟨267, true, (137807/1000000)⟩, ⟨46, true, (154181/1000000)⟩, ⟨157, true, (62933/500000)⟩, ⟨36, true, (113551/500000)⟩, ⟨578, true, (286749/1000000)⟩, ⟨346, true, (106797/1000000)⟩, ⟨256, true, (87311/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨268, true, (27307/250000)⟩, ⟨267, true, (137807/1000000)⟩, ⟨46, true, (154181/1000000)⟩, ⟨157, true, (62933/500000)⟩, ⟨36, true, (113551/500000)⟩, ⟨578, true, (286749/1000000)⟩, ⟨346, true, (106797/1000000)⟩, ⟨256, true, (87311/500000)⟩, ⟨127, true, (70013/500000)⟩, ⟨79, true, (3969/31250)⟩, ⟨789, true, (169311/1000000)⟩, ⟨137, true, (2642/15625)⟩, ⟨67, true, (134429/1000000)⟩, ⟨368, true, (11763/100000)⟩, ⟨59, true, (140531/1000000)⟩, ⟨345, true, (137317/1000000)⟩, ⟨236, true, (62499/500000)⟩, ⟨169, true, (63211/200000)⟩, ⟨148, true, (76981/200000)⟩, ⟨146, true, (313427/1000000)⟩, ⟨359, true, (380439/1000000)⟩, ⟨357, true, (8001/25000)⟩, ⟨239, true, (398173/1000000)⟩, ⟨18, true, (76931/200000)⟩, ⟨45, true, (327399/1000000)⟩, ⟨25, true, (329/1000)⟩, ⟨157, false, (177091/500000)⟩, ⟨237, true, (212173/1000000)⟩, ⟨27, true, (143/1000)⟩, ⟨568, false, (72371/200000)⟩, ⟨136, true, (179039/1000000)⟩, ⟨467, true, (127427/1000000)⟩, ⟨567, true, (3351/25000)⟩, ⟨456, true, (151443/1000000)⟩, ⟨69, false, (587327/1000000)⟩, ⟨357, false, (446641/1000000)⟩, ⟨78, false, (223149/500000)⟩, ⟨37, false, (464209/1000000)⟩, ⟨35, true, (7011/10000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 25, 26, 27, 31, 34, 35, 36, 37, 38, 39, 41, 46, 47, 50, 51, 54, 56, 63, 64, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [38, 51, 21, 73, 75, 13, 29], ⟨37, true, (146337/500000)⟩⟩, ⟨.polynomial 31, [39, 52, 22, 74, 76, 14, 38], ⟨568, true, (114071/500000)⟩⟩, ⟨.polynomial 97, [6, 4, 8], ⟨34, true, (6101/12500)⟩⟩, ⟨.polynomial 35, [2, 78, 24], ⟨35, true, (352857/500000)⟩⟩, ⟨.polynomial 35, [53, 79, 25], ⟨37, false, (92691/200000)⟩⟩, ⟨.polynomial 78, [52, 78, 3], ⟨56, false, (555353/1000000)⟩⟩, ⟨.polynomial 41, [18, 79, 57], ⟨78, true, (320429/1000000)⟩⟩, ⟨.polynomial 42, [19, 41, 57], ⟨79, false, (179949/500000)⟩⟩]
def state49 : List Endpoint := [⟨79, false, (179949/500000)⟩, ⟨78, true, (320429/1000000)⟩, ⟨56, false, (555353/1000000)⟩, ⟨37, false, (92691/200000)⟩, ⟨35, true, (352857/500000)⟩, ⟨34, true, (6101/12500)⟩, ⟨568, true, (114071/500000)⟩, ⟨37, true, (146337/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 42, [20, 17, 58], ⟨69, true, (354437/1000000)⟩⟩, ⟨.polynomial 79, [25, 78, 15], ⟨234, true, (64959/200000)⟩⟩, ⟨.polynomial 43, [26, 17, 72], ⟨235, true, (19631/50000)⟩⟩, ⟨.polynomial 44, [18, 11, 9], ⟨258, true, (63999/125000)⟩⟩, ⟨.polynomial 94, [13, 12, 63], ⟨278, true, (68007/200000)⟩⟩, ⟨.polynomial 45, [14, 80, 63], ⟨269, true, (323807/1000000)⟩⟩, ⟨.polynomial 80, [20, 75, 45], ⟨347, true, (40903/125000)⟩⟩, ⟨.polynomial 81, [76, 28, 66], ⟨378, true, (30363/100000)⟩⟩]
def state50 : List Endpoint := [⟨378, true, (30363/100000)⟩, ⟨347, true, (40903/125000)⟩, ⟨269, true, (323807/1000000)⟩, ⟨278, true, (68007/200000)⟩, ⟨258, true, (63999/125000)⟩, ⟨235, true, (19631/50000)⟩, ⟨234, true, (64959/200000)⟩, ⟨69, true, (354437/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 48, [19, 48, 70], ⟨156, true, (176453/500000)⟩⟩, ⟨.polynomial 49, [1, 53], ⟨38, true, (171167/1000000)⟩⟩, ⟨.polynomial 50, [2, 53], ⟨358, true, (34213/200000)⟩⟩, ⟨.polynomial 51, [9], ⟨123, true, (64959/200000)⟩⟩, ⟨.polynomial 53, [35], ⟨135, false, (862683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 42, 96, 20, 3, 68], ⟨78, false, (445293/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 54, 34, 97, 96, 77, 39], ⟨179, true, (130353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [70, 28, 16, 98, 72, 4], ⟨357, false, (88983/200000)⟩⟩]
def state51 : List Endpoint := [⟨357, false, (88983/200000)⟩, ⟨179, true, (130353/1000000)⟩, ⟨78, false, (445293/1000000)⟩, ⟨135, false, (862683/1000000)⟩, ⟨123, true, (64959/200000)⟩, ⟨358, true, (34213/200000)⟩, ⟨38, true, (171167/1000000)⟩, ⟨156, true, (176453/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 29, 17, 99, 72, 64], ⟨378, false, (421279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [72, 30, 18, 100, 72], ⟨578, false, (231533/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [60, 76, 35, 38, 50, 59, 83], ⟨457, true, (142753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 78, 100, 39, 19, 73], ⟨69, false, (292773/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 79, 101, 40, 52, 1, 86], ⟨456, true, (30469/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [7, 80, 102, 41, 104, 3], ⟨567, false, (12511/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 81, 103, 42, 102, 40], ⟨689, true, (180303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 0, 22, 104, 109, 102, 53], ⟨236, true, (6269/50000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (6269/50000)⟩, ⟨689, true, (180303/1000000)⟩, ⟨567, false, (12511/50000)⟩, ⟨456, true, (30469/200000)⟩, ⟨69, false, (292773/500000)⟩, ⟨457, true, (142753/1000000)⟩, ⟨578, false, (231533/500000)⟩, ⟨378, false, (421279/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 38, 101, 0, 57, 28, 56], ⟨56, true, (190483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [78, 39, 102, 1, 101, 54, 6], ⟨567, true, (33611/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [78, 37, 42, 102, 103, 5, 53], ⟨467, true, (127897/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [77, 4, 21, 35, 112, 58, 109], ⟨16, true, (200747/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [78, 46, 103, 23, 113, 59, 110], ⟨17, true, (24789/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [78, 56, 67, 43, 57, 94, 92], ⟨569, true, (39157/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [79, 94, 49, 23, 58, 95, 93], ⟨579, true, (61749/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 22, 69, 101, 103, 97, 57], ⟨468, true, (31117/250000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (31117/250000)⟩, ⟨579, true, (61749/500000)⟩, ⟨569, true, (39157/200000)⟩, ⟨17, true, (24789/200000)⟩, ⟨16, true, (200747/1000000)⟩, ⟨467, true, (127897/1000000)⟩, ⟨567, true, (33611/250000)⟩, ⟨56, true, (190483/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨468, true, (31117/250000)⟩, ⟨579, true, (61749/500000)⟩, ⟨569, true, (39157/200000)⟩, ⟨17, true, (24789/200000)⟩, ⟨16, true, (200747/1000000)⟩, ⟨467, true, (127897/1000000)⟩, ⟨567, true, (33611/250000)⟩, ⟨56, true, (190483/500000)⟩, ⟨689, true, (180303/1000000)⟩, ⟨567, false, (12511/50000)⟩, ⟨456, true, (30469/200000)⟩, ⟨69, false, (292773/500000)⟩, ⟨457, true, (142753/1000000)⟩, ⟨578, false, (231533/500000)⟩, ⟨378, false, (421279/1000000)⟩, ⟨357, false, (88983/200000)⟩, ⟨179, true, (130353/1000000)⟩, ⟨78, false, (445293/1000000)⟩, ⟨135, false, (862683/1000000)⟩, ⟨123, true, (64959/200000)⟩, ⟨358, true, (34213/200000)⟩, ⟨278, true, (68007/200000)⟩, ⟨258, true, (63999/125000)⟩, ⟨235, true, (19631/50000)⟩, ⟨78, true, (320429/1000000)⟩, ⟨56, false, (555353/1000000)⟩, ⟨37, false, (92691/200000)⟩, ⟨35, true, (352857/500000)⟩, ⟨34, true, (6101/12500)⟩, ⟨568, true, (114071/500000)⟩, ⟨37, true, (146337/500000)⟩, ⟨46, true, (154181/1000000)⟩, ⟨157, true, (62933/500000)⟩, ⟨36, true, (113551/500000)⟩, ⟨346, true, (106797/1000000)⟩, ⟨256, true, (87311/500000)⟩, ⟨789, true, (169311/1000000)⟩, ⟨137, true, (2642/15625)⟩, ⟨368, true, (11763/100000)⟩, ⟨59, true, (140531/1000000)⟩, ⟨148, true, (76981/200000)⟩, ⟨357, true, (8001/25000)⟩, ⟨25, true, (329/1000)⟩, ⟨157, false, (177091/500000)⟩, ⟨237, true, (212173/1000000)⟩, ⟨27, true, (143/1000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 50, 51, 53, 54, 58, 61, 65, 66, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 32, 37, 41, 71, 65, 40], ⟨478, true, (201291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 7, 69, 70, 85, 43, 46], ⟨26, true, (76391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [17, 8, 70, 71, 25, 46], ⟨236, true, (126419/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 9, 71, 72, 73, 40], ⟨136, true, (18041/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 10, 72, 73, 22, 47], ⟨156, false, (576067/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 63, 43, 73, 31, 60], ⟨36, false, (45949/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 64, 44, 74, 36, 30], ⟨67, true, (67673/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 65, 45, 75, 54, 20], ⟨568, false, (361291/1000000)⟩⟩]
def state54 : List Endpoint := [⟨568, false, (361291/1000000)⟩, ⟨67, true, (67673/500000)⟩, ⟨36, false, (45949/125000)⟩, ⟨156, false, (576067/1000000)⟩, ⟨136, true, (18041/100000)⟩, ⟨236, true, (126419/1000000)⟩, ⟨26, true, (76391/500000)⟩, ⟨478, true, (201291/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 69, 14, 40, 50, 91, 6], ⟨27, true, (144161/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 70, 15, 41, 32, 28, 6], ⟨237, true, (215691/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [5, 71, 16, 42, 5], ⟨157, false, (348623/1000000)⟩⟩, ⟨.polynomial 54, [2, 92, 86], ⟨25, true, (330161/1000000)⟩⟩, ⟨.polynomial 55, [94, 93, 24], ⟨45, true, (328753/1000000)⟩⟩, ⟨.polynomial 82, [44, 92, 13], ⟨48, true, (371649/1000000)⟩⟩, ⟨.polynomial 98, [21, 93, 43], ⟨58, true, (175527/250000)⟩⟩, ⟨.polynomial 56, [19, 94, 75], ⟨18, true, (386747/1000000)⟩⟩]
def state55 : List Endpoint := [⟨18, true, (386747/1000000)⟩, ⟨58, true, (175527/250000)⟩, ⟨48, true, (371649/1000000)⟩, ⟨45, true, (328753/1000000)⟩, ⟨25, true, (330161/1000000)⟩, ⟨157, false, (348623/1000000)⟩, ⟨237, true, (215691/1000000)⟩, ⟨27, true, (144161/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [9, 95, 74], ⟨78, true, (160673/500000)⟩⟩, ⟨.polynomial 58, [14, 93, 51], ⟨234, true, (40777/125000)⟩⟩, ⟨.polynomial 84, [15, 53, 87], ⟨235, true, (394041/1000000)⟩⟩, ⟨.polynomial 61, [88, 87, 25], ⟨357, true, (80111/250000)⟩⟩, ⟨.polynomial 62, [89, 87, 22], ⟨359, true, (76357/200000)⟩⟩, ⟨.polynomial 95, [58, 87, 37], ⟨139, true, (392441/1000000)⟩⟩, ⟨.polynomial 63, [85, 27, 83], ⟨146, true, (313897/1000000)⟩⟩, ⟨.polynomial 86, [86, 22, 82], ⟨148, true, (387291/1000000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (387291/1000000)⟩, ⟨146, true, (313897/1000000)⟩, ⟨139, true, (392441/1000000)⟩, ⟨359, true, (76357/200000)⟩, ⟨357, true, (80111/250000)⟩, ⟨235, true, (394041/1000000)⟩, ⟨234, true, (40777/125000)⟩, ⟨78, true, (160673/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 64, [85, 40, 81], ⟨169, true, (316353/1000000)⟩⟩, ⟨.polynomial 65, [84, 41, 61], ⟨189, true, (49083/125000)⟩⟩, ⟨.polynomial 99, [110, 13, 14, 54, 82], ⟨24, true, (218733/1000000)⟩⟩, ⟨.polynomial 5, [12, 107, 66, 11, 80], ⟨15, true, (27301/200000)⟩⟩, ⟨.polynomial 100, [9, 96, 18, 97, 43], ⟨236, true, (127451/1000000)⟩⟩, ⟨.polynomial 67, [17, 94, 16, 51, 83], ⟨245, true, (56767/250000)⟩⟩, ⟨.polynomial 87, [57, 95, 17, 50, 84], ⟨345, true, (69521/500000)⟩⟩, ⟨.polynomial 68, [18, 93, 3, 95, 77], ⟨59, true, (141401/1000000)⟩⟩]
def state57 : List Endpoint := [⟨59, true, (141401/1000000)⟩, ⟨345, true, (69521/500000)⟩, ⟨245, true, (56767/250000)⟩, ⟨236, true, (127451/1000000)⟩, ⟨15, true, (27301/200000)⟩, ⟨24, true, (218733/1000000)⟩, ⟨189, true, (49083/125000)⟩, ⟨169, true, (316353/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [101, 90, 100, 61, 41], ⟨368, true, (119359/1000000)⟩⟩, ⟨.polynomial 70, [63, 91, 16, 101, 47], ⟨67, true, (33887/250000)⟩⟩, ⟨.polynomial 72, [30, 115, 95, 61, 102, 6, 59], ⟨137, true, (137/800)⟩⟩, ⟨.polynomial 73, [93, 3, 43, 116, 92, 20, 60], ⟨789, true, (21431/125000)⟩⟩, ⟨.polynomial 96, [98, 66, 14, 117, 15, 39, 54], ⟨79, true, (12871/100000)⟩⟩, ⟨.polynomial 74, [21, 111, 11, 28, 117, 58, 90], ⟨127, true, (70849/500000)⟩⟩, ⟨.polynomial 75, [8, 34, 48, 57, 114, 108, 86], ⟨256, true, (176827/1000000)⟩⟩, ⟨.polynomial 90, [26, 6, 104, 72, 25, 108, 93], ⟨346, true, (108299/1000000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (108299/1000000)⟩, ⟨256, true, (176827/1000000)⟩, ⟨127, true, (70849/500000)⟩, ⟨79, true, (12871/100000)⟩, ⟨789, true, (21431/125000)⟩, ⟨137, true, (137/800)⟩, ⟨67, true, (33887/250000)⟩, ⟨368, true, (119359/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨346, true, (108299/1000000)⟩, ⟨256, true, (176827/1000000)⟩, ⟨127, true, (70849/500000)⟩, ⟨79, true, (12871/100000)⟩, ⟨789, true, (21431/125000)⟩, ⟨137, true, (137/800)⟩, ⟨67, true, (33887/250000)⟩, ⟨368, true, (119359/1000000)⟩, ⟨59, true, (141401/1000000)⟩, ⟨345, true, (69521/500000)⟩, ⟨236, true, (127451/1000000)⟩, ⟨24, true, (218733/1000000)⟩, ⟨189, true, (49083/125000)⟩, ⟨169, true, (316353/1000000)⟩, ⟨148, true, (387291/1000000)⟩, ⟨146, true, (313897/1000000)⟩, ⟨359, true, (76357/200000)⟩, ⟨357, true, (80111/250000)⟩, ⟨235, true, (394041/1000000)⟩, ⟨234, true, (40777/125000)⟩, ⟨78, true, (160673/500000)⟩, ⟨18, true, (386747/1000000)⟩, ⟨58, true, (175527/250000)⟩, ⟨45, true, (328753/1000000)⟩, ⟨25, true, (330161/1000000)⟩, ⟨157, false, (348623/1000000)⟩, ⟨237, true, (215691/1000000)⟩, ⟨27, true, (144161/1000000)⟩, ⟨568, false, (361291/1000000)⟩, ⟨36, false, (45949/125000)⟩, ⟨136, true, (18041/100000)⟩, ⟨26, true, (76391/500000)⟩, ⟨579, true, (61749/500000)⟩, ⟨467, true, (127897/1000000)⟩, ⟨567, true, (33611/250000)⟩, ⟨456, true, (30469/200000)⟩, ⟨69, false, (292773/500000)⟩, ⟨578, false, (231533/500000)⟩, ⟨357, false, (88983/200000)⟩, ⟨78, false, (445293/1000000)⟩, ⟨123, true, (64959/200000)⟩, ⟨37, false, (92691/200000)⟩, ⟨35, true, (352857/500000)⟩, ⟨568, true, (114071/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 38, 41, 45, 46, 50, 51, 53, 55, 57, 59, 66, 67, 69, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 24, [79, 7, 20, 67, 22, 66, 29], ⟨578, true, (289129/1000000)⟩⟩, ⟨.polynomial 24, [80, 8, 21, 68, 23, 67, 38], ⟨36, true, (229517/1000000)⟩⟩, ⟨.polynomial 92, [23, 34, 14, 81, 80, 1, 53], ⟨157, true, (126833/1000000)⟩⟩, ⟨.polynomial 101, [14, 46, 77, 25, 34, 66, 51], ⟨46, true, (156753/1000000)⟩⟩, ⟨.polynomial 30, [23, 63, 79, 70, 44, 37, 50], ⟨267, true, (69441/500000)⟩⟩, ⟨.polynomial 93, [87, 48, 23, 82, 29, 12, 59], ⟨268, true, (110977/1000000)⟩⟩, ⟨.polynomial 31, [48, 62, 23, 83, 85, 13, 34], ⟨37, true, (294867/1000000)⟩⟩, ⟨.polynomial 31, [49, 63, 24, 84, 86, 14, 48], ⟨568, true, (229867/1000000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (229867/1000000)⟩, ⟨37, true, (294867/1000000)⟩, ⟨268, true, (110977/1000000)⟩, ⟨267, true, (69441/500000)⟩, ⟨46, true, (156753/1000000)⟩, ⟨157, true, (126833/1000000)⟩, ⟨36, true, (229517/1000000)⟩, ⟨578, true, (289129/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 97, [6, 4, 8], ⟨34, true, (494569/1000000)⟩⟩, ⟨.polynomial 35, [2, 88, 26], ⟨35, true, (708311/1000000)⟩⟩, ⟨.polynomial 35, [64, 89, 27], ⟨37, false, (463051/1000000)⟩⟩, ⟨.polynomial 78, [63, 88, 3], ⟨56, false, (138407/250000)⟩⟩, ⟨.polynomial 41, [18, 89, 68], ⟨78, true, (80387/250000)⟩⟩, ⟨.polynomial 42, [19, 49, 68], ⟨79, false, (178499/500000)⟩⟩, ⟨.polynomial 79, [24, 88, 14], ⟨234, true, (263/800)⟩⟩, ⟨.polynomial 43, [25, 16, 82], ⟨235, true, (198639/500000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (198639/500000)⟩, ⟨234, true, (263/800)⟩, ⟨79, false, (178499/500000)⟩, ⟨78, true, (80387/250000)⟩, ⟨56, false, (138407/250000)⟩, ⟨37, false, (463051/1000000)⟩, ⟨35, true, (708311/1000000)⟩, ⟨34, true, (494569/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 44, [17, 10, 8], ⟨258, true, (517671/1000000)⟩⟩, ⟨.polynomial 94, [12, 11, 73], ⟨278, true, (342859/1000000)⟩⟩, ⟨.polynomial 45, [13, 90, 73], ⟨269, true, (162441/500000)⟩⟩, ⟨.polynomial 80, [19, 85, 52], ⟨347, true, (82299/250000)⟩⟩, ⟨.polynomial 81, [86, 27, 76], ⟨378, true, (305359/1000000)⟩⟩, ⟨.polynomial 48, [18, 55, 80], ⟨156, true, (354277/1000000)⟩⟩, ⟨.polynomial 49, [1, 61], ⟨38, true, (172441/1000000)⟩⟩, ⟨.polynomial 50, [2, 61], ⟨358, true, (86277/500000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (86277/500000)⟩, ⟨38, true, (172441/1000000)⟩, ⟨156, true, (354277/1000000)⟩, ⟨378, true, (305359/1000000)⟩, ⟨347, true, (82299/250000)⟩, ⟨269, true, (162441/500000)⟩, ⟨278, true, (342859/1000000)⟩, ⟨258, true, (517671/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 51, [9], ⟨123, true, (263/800)⟩⟩, ⟨.polynomial 53, [34], ⟨135, false, (430479/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [80, 43, 105, 19, 3, 78], ⟨78, false, (222377/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [15, 61, 33, 106, 105, 87, 40], ⟨179, true, (130519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 27, 15, 107, 82, 4], ⟨357, false, (221819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 28, 16, 108, 82, 74], ⟨378, false, (421263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [82, 29, 17, 109, 82], ⟨578, false, (461947/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [67, 86, 34, 37, 54, 66, 93], ⟨457, true, (2242/15625)⟩⟩]
def state62 : List Endpoint := [⟨457, true, (2242/15625)⟩, ⟨578, false, (461947/1000000)⟩, ⟨378, false, (421263/1000000)⟩, ⟨357, false, (221819/500000)⟩, ⟨179, true, (130519/1000000)⟩, ⟨78, false, (222377/500000)⟩, ⟨135, false, (430479/500000)⟩, ⟨123, true, (263/800)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 88, 109, 38, 18, 83], ⟨69, false, (584587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 89, 110, 39, 56, 1, 96], ⟨456, true, (76427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [7, 90, 111, 40, 113, 3], ⟨567, false, (249311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 91, 112, 41, 111, 39], ⟨689, true, (22621/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [86, 36, 110, 46, 60, 26, 59], ⟨56, true, (95617/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [87, 37, 111, 47, 110, 54, 5], ⟨567, true, (134799/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [87, 35, 40, 111, 112, 4, 53], ⟨467, true, (64079/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [86, 3, 20, 33, 120, 60, 117], ⟨16, true, (5047/25000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (5047/25000)⟩, ⟨467, true, (64079/500000)⟩, ⟨567, true, (134799/1000000)⟩, ⟨56, true, (95617/250000)⟩, ⟨689, true, (22621/125000)⟩, ⟨567, false, (249311/1000000)⟩, ⟨456, true, (76427/500000)⟩, ⟨69, false, (584587/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨16, true, (5047/25000)⟩, ⟨467, true, (64079/500000)⟩, ⟨567, true, (134799/1000000)⟩, ⟨56, true, (95617/250000)⟩, ⟨689, true, (22621/125000)⟩, ⟨567, false, (249311/1000000)⟩, ⟨456, true, (76427/500000)⟩, ⟨69, false, (584587/1000000)⟩, ⟨457, true, (2242/15625)⟩, ⟨578, false, (461947/1000000)⟩, ⟨378, false, (421263/1000000)⟩, ⟨357, false, (221819/500000)⟩, ⟨179, true, (130519/1000000)⟩, ⟨78, false, (222377/500000)⟩, ⟨135, false, (430479/500000)⟩, ⟨123, true, (263/800)⟩, ⟨358, true, (86277/500000)⟩, ⟨156, true, (354277/1000000)⟩, ⟨347, true, (82299/250000)⟩, ⟨278, true, (342859/1000000)⟩, ⟨258, true, (517671/1000000)⟩, ⟨235, true, (198639/500000)⟩, ⟨78, true, (80387/250000)⟩, ⟨56, false, (138407/250000)⟩, ⟨37, false, (463051/1000000)⟩, ⟨35, true, (708311/1000000)⟩, ⟨34, true, (494569/1000000)⟩, ⟨568, true, (229867/1000000)⟩, ⟨37, true, (294867/1000000)⟩, ⟨46, true, (156753/1000000)⟩, ⟨157, true, (126833/1000000)⟩, ⟨36, true, (229517/1000000)⟩, ⟨346, true, (108299/1000000)⟩, ⟨256, true, (176827/1000000)⟩, ⟨789, true, (21431/125000)⟩, ⟨137, true, (137/800)⟩, ⟨368, true, (119359/1000000)⟩, ⟨59, true, (141401/1000000)⟩, ⟨148, true, (387291/1000000)⟩, ⟨146, true, (313897/1000000)⟩, ⟨359, true, (76357/200000)⟩, ⟨357, true, (80111/250000)⟩, ⟨18, true, (386747/1000000)⟩, ⟨25, true, (330161/1000000)⟩, ⟨157, false, (348623/1000000)⟩, ⟨237, true, (215691/1000000)⟩, ⟨27, true, (144161/1000000)⟩, ⟨136, true, (18041/100000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 40, 41, 44, 45, 47, 48, 54, 55, 56, 57, 61, 64, 65, 66, 67, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [51, 34, 76, 19, 85, 42, 82], ⟨17, true, (124167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 40, 48, 33, 41, 67, 65], ⟨569, true, (196421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 67, 37, 20, 42, 68, 66], ⟨579, true, (123641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 20, 50, 74, 76, 70, 41], ⟨468, true, (124789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 34, 39, 45, 77, 71, 42], ⟨478, true, (202533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 7, 75, 76, 91, 48, 51], ⟨26, true, (153441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [17, 8, 76, 77, 27, 51], ⟨236, true, (8031/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 9, 77, 78, 79, 42], ⟨136, true, (90691/500000)⟩⟩]
def state64 : List Endpoint := [⟨136, true, (90691/500000)⟩, ⟨236, true, (8031/62500)⟩, ⟨26, true, (153441/1000000)⟩, ⟨478, true, (202533/1000000)⟩, ⟨468, true, (124789/1000000)⟩, ⟨579, true, (123641/1000000)⟩, ⟨569, true, (196421/1000000)⟩, ⟨17, true, (124167/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 10, 78, 79, 22, 52], ⟨156, false, (22923/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 69, 45, 79, 33, 66], ⟨36, false, (18371/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 70, 46, 80, 38, 32], ⟨67, true, (68041/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 71, 47, 81, 60, 20], ⟨568, false, (360967/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 75, 14, 42, 55, 97, 6], ⟨27, true, (144863/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 76, 15, 43, 34, 28, 6], ⟨237, true, (109609/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [5, 77, 16, 44, 5], ⟨157, false, (86319/250000)⟩⟩, ⟨.polynomial 54, [2, 98, 92], ⟨25, true, (330863/1000000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (330863/1000000)⟩, ⟨157, false, (86319/250000)⟩, ⟨237, true, (109609/500000)⟩, ⟨27, true, (144863/1000000)⟩, ⟨568, false, (360967/1000000)⟩, ⟨67, true, (68041/500000)⟩, ⟨36, false, (18371/50000)⟩, ⟨156, false, (22923/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 55, [100, 99, 24], ⟨45, true, (20593/62500)⟩⟩, ⟨.polynomial 82, [46, 98, 13], ⟨48, true, (187271/500000)⟩⟩, ⟨.polynomial 98, [21, 99, 45], ⟨58, true, (141067/200000)⟩⟩, ⟨.polynomial 56, [19, 100, 81], ⟨18, true, (9697/25000)⟩⟩, ⟨.polynomial 57, [9, 101, 80], ⟨78, true, (161041/500000)⟩⟩, ⟨.polynomial 58, [14, 99, 53], ⟨234, true, (65959/200000)⟩⟩, ⟨.polynomial 84, [15, 55, 93], ⟨235, true, (398323/1000000)⟩⟩, ⟨.polynomial 61, [94, 93, 25], ⟨357, true, (320799/1000000)⟩⟩]
def state66 : List Endpoint := [⟨357, true, (320799/1000000)⟩, ⟨235, true, (398323/1000000)⟩, ⟨234, true, (65959/200000)⟩, ⟨78, true, (161041/500000)⟩, ⟨18, true, (9697/25000)⟩, ⟨58, true, (141067/200000)⟩, ⟨48, true, (187271/500000)⟩, ⟨45, true, (20593/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 62, [95, 93, 22], ⟨359, true, (382421/1000000)⟩⟩, ⟨.polynomial 95, [60, 93, 37], ⟨139, true, (394769/1000000)⟩⟩, ⟨.polynomial 63, [91, 27, 89], ⟨146, true, (157079/500000)⟩⟩, ⟨.polynomial 86, [92, 22, 88], ⟨148, true, (388533/1000000)⟩⟩, ⟨.polynomial 64, [91, 40, 87], ⟨169, true, (316519/1000000)⟩⟩, ⟨.polynomial 65, [90, 41, 63], ⟨189, true, (394967/1000000)⟩⟩, ⟨.polynomial 99, [116, 13, 14, 56, 88], ⟨24, true, (55413/250000)⟩⟩, ⟨.polynomial 5, [12, 113, 68, 11, 86], ⟨15, true, (68707/500000)⟩⟩]
def state67 : List Endpoint := [⟨15, true, (68707/500000)⟩, ⟨24, true, (55413/250000)⟩, ⟨189, true, (394967/1000000)⟩, ⟨169, true, (316519/1000000)⟩, ⟨148, true, (388533/1000000)⟩, ⟨146, true, (157079/500000)⟩, ⟨139, true, (394769/1000000)⟩, ⟨359, true, (382421/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨15, true, (68707/500000)⟩, ⟨24, true, (55413/250000)⟩, ⟨189, true, (394967/1000000)⟩, ⟨169, true, (316519/1000000)⟩, ⟨148, true, (388533/1000000)⟩, ⟨146, true, (157079/500000)⟩, ⟨139, true, (394769/1000000)⟩, ⟨359, true, (382421/1000000)⟩, ⟨357, true, (320799/1000000)⟩, ⟨235, true, (398323/1000000)⟩, ⟨234, true, (65959/200000)⟩, ⟨78, true, (161041/500000)⟩, ⟨18, true, (9697/25000)⟩, ⟨58, true, (141067/200000)⟩, ⟨48, true, (187271/500000)⟩, ⟨45, true, (20593/62500)⟩, ⟨25, true, (330863/1000000)⟩, ⟨157, false, (86319/250000)⟩, ⟨237, true, (109609/500000)⟩, ⟨27, true, (144863/1000000)⟩, ⟨568, false, (360967/1000000)⟩, ⟨36, false, (18371/50000)⟩, ⟨136, true, (90691/500000)⟩, ⟨26, true, (153441/1000000)⟩, ⟨579, true, (123641/1000000)⟩, ⟨17, true, (124167/1000000)⟩, ⟨467, true, (64079/500000)⟩, ⟨567, true, (134799/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨567, false, (249311/1000000)⟩, ⟨456, true, (76427/500000)⟩, ⟨69, false, (584587/1000000)⟩, ⟨578, false, (461947/1000000)⟩, ⟨378, false, (421263/1000000)⟩, ⟨357, false, (221819/500000)⟩, ⟨78, false, (222377/500000)⟩, ⟨135, false, (430479/500000)⟩, ⟨123, true, (263/800)⟩, ⟨358, true, (86277/500000)⟩, ⟨278, true, (342859/1000000)⟩, ⟨258, true, (517671/1000000)⟩, ⟨56, false, (138407/250000)⟩, ⟨37, false, (463051/1000000)⟩, ⟨35, true, (708311/1000000)⟩, ⟨568, true, (229867/1000000)⟩, ⟨37, true, (294867/1000000)⟩, ⟨36, true, (229517/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 29, 31, 33, 34, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 51, 52, 55, 56, 57, 59, 60, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [9, 69, 18, 70, 34], ⟨236, true, (25891/200000)⟩⟩, ⟨.polynomial 67, [17, 67, 16, 41, 56], ⟨245, true, (114853/500000)⟩⟩, ⟨.polynomial 87, [45, 68, 17, 40, 57], ⟨345, true, (7001/50000)⟩⟩, ⟨.polynomial 68, [18, 66, 3, 68, 50], ⟨59, true, (141901/1000000)⟩⟩, ⟨.polynomial 69, [74, 63, 73, 48, 33], ⟨368, true, (60219/500000)⟩⟩, ⟨.polynomial 70, [50, 64, 16, 74, 38], ⟨67, true, (681/5000)⟩⟩, ⟨.polynomial 72, [28, 88, 68, 49, 75, 6, 47], ⟨137, true, (21567/125000)⟩⟩, ⟨.polynomial 73, [66, 3, 35, 89, 65, 20, 48], ⟨789, true, (2159/12500)⟩⟩]
def state68 : List Endpoint := [⟨789, true, (2159/12500)⟩, ⟨137, true, (21567/125000)⟩, ⟨67, true, (681/5000)⟩, ⟨368, true, (60219/500000)⟩, ⟨59, true, (141901/1000000)⟩, ⟨345, true, (7001/50000)⟩, ⟨245, true, (114853/500000)⟩, ⟨236, true, (25891/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 96, [71, 53, 14, 90, 15, 33, 44], ⟨79, true, (64823/500000)⟩⟩, ⟨.polynomial 74, [21, 84, 11, 28, 90, 48, 63], ⟨127, true, (142813/1000000)⟩⟩, ⟨.polynomial 75, [8, 32, 40, 47, 87, 81, 59], ⟨256, true, (178503/1000000)⟩⟩, ⟨.polynomial 90, [26, 6, 77, 57, 25, 81, 66], ⟨346, true, (109367/1000000)⟩⟩, ⟨.polynomial 24, [94, 7, 23, 82, 25, 81, 33], ⟨578, true, (14527/50000)⟩⟩, ⟨.polynomial 24, [95, 8, 24, 83, 26, 82, 45], ⟨36, true, (14443/62500)⟩⟩, ⟨.polynomial 92, [26, 38, 16, 96, 95, 1, 68], ⟨157, true, (2549/20000)⟩⟩, ⟨.polynomial 101, [16, 59, 92, 28, 38, 81, 66], ⟨46, true, (158461/1000000)⟩⟩]
def state69 : List Endpoint := [⟨46, true, (158461/1000000)⟩, ⟨157, true, (2549/20000)⟩, ⟨36, true, (14443/62500)⟩, ⟨578, true, (14527/50000)⟩, ⟨346, true, (109367/1000000)⟩, ⟨256, true, (178503/1000000)⟩, ⟨127, true, (142813/1000000)⟩, ⟨79, true, (64823/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [26, 78, 94, 85, 53, 42, 65], ⟨267, true, (139937/1000000)⟩⟩, ⟨.polynomial 93, [102, 61, 26, 97, 33, 12, 74], ⟨268, true, (112117/1000000)⟩⟩, ⟨.polynomial 31, [61, 77, 26, 98, 100, 13, 38], ⟨37, true, (296171/1000000)⟩⟩, ⟨.polynomial 31, [62, 78, 27, 99, 101, 14, 61], ⟨568, true, (230877/1000000)⟩⟩, ⟨.polynomial 97, [6, 4, 8], ⟨34, true, (124729/250000)⟩⟩, ⟨.polynomial 34, [78, 7, 91], ⟨56, false, (552407/1000000)⟩⟩, ⟨.polynomial 35, [3, 104, 30], ⟨35, true, (70997/100000)⟩⟩, ⟨.polynomial 35, [80, 105, 31], ⟨37, false, (57837/125000)⟩⟩]
def state70 : List Endpoint := [⟨37, false, (57837/125000)⟩, ⟨35, true, (70997/100000)⟩, ⟨56, false, (552407/1000000)⟩, ⟨34, true, (124729/250000)⟩, ⟨568, true, (230877/1000000)⟩, ⟨37, true, (296171/1000000)⟩, ⟨268, true, (112117/1000000)⟩, ⟨267, true, (139937/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 41, [18, 104, 83], ⟨78, true, (1611/5000)⟩⟩, ⟨.polynomial 42, [19, 56, 83], ⟨79, false, (355387/1000000)⟩⟩, ⟨.polynomial 79, [25, 103, 14], ⟨234, true, (165911/500000)⟩⟩, ⟨.polynomial 43, [26, 16, 97], ⟨235, true, (200479/500000)⟩⟩, ⟨.polynomial 44, [17, 10, 8], ⟨258, true, (521497/1000000)⟩⟩, ⟨.polynomial 94, [12, 11, 88], ⟨278, true, (172527/500000)⟩⟩, ⟨.polynomial 45, [13, 105, 88], ⟨269, true, (325937/1000000)⟩⟩, ⟨.polynomial 80, [19, 100, 57], ⟨347, true, (13221/40000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (13221/40000)⟩, ⟨269, true, (325937/1000000)⟩, ⟨278, true, (172527/500000)⟩, ⟨258, true, (521497/1000000)⟩, ⟨235, true, (200479/500000)⟩, ⟨234, true, (165911/500000)⟩, ⟨79, false, (355387/1000000)⟩, ⟨78, true, (1611/5000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨347, true, (13221/40000)⟩, ⟨269, true, (325937/1000000)⟩, ⟨278, true, (172527/500000)⟩, ⟨258, true, (521497/1000000)⟩, ⟨235, true, (200479/500000)⟩, ⟨234, true, (165911/500000)⟩, ⟨79, false, (355387/1000000)⟩, ⟨78, true, (1611/5000)⟩, ⟨37, false, (57837/125000)⟩, ⟨35, true, (70997/100000)⟩, ⟨56, false, (552407/1000000)⟩, ⟨34, true, (124729/250000)⟩, ⟨568, true, (230877/1000000)⟩, ⟨37, true, (296171/1000000)⟩, ⟨268, true, (112117/1000000)⟩, ⟨46, true, (158461/1000000)⟩, ⟨157, true, (2549/20000)⟩, ⟨36, true, (14443/62500)⟩, ⟨578, true, (14527/50000)⟩, ⟨346, true, (109367/1000000)⟩, ⟨256, true, (178503/1000000)⟩, ⟨127, true, (142813/1000000)⟩, ⟨79, true, (64823/500000)⟩, ⟨789, true, (2159/12500)⟩, ⟨137, true, (21567/125000)⟩, ⟨67, true, (681/5000)⟩, ⟨368, true, (60219/500000)⟩, ⟨59, true, (141901/1000000)⟩, ⟨345, true, (7001/50000)⟩, ⟨236, true, (25891/200000)⟩, ⟨169, true, (316519/1000000)⟩, ⟨148, true, (388533/1000000)⟩, ⟨146, true, (157079/500000)⟩, ⟨359, true, (382421/1000000)⟩, ⟨357, true, (320799/1000000)⟩, ⟨18, true, (9697/25000)⟩, ⟨45, true, (20593/62500)⟩, ⟨25, true, (330863/1000000)⟩, ⟨157, false, (86319/250000)⟩, ⟨237, true, (109609/500000)⟩, ⟨27, true, (144863/1000000)⟩, ⟨136, true, (90691/500000)⟩, ⟨567, true, (134799/1000000)⟩, ⟨456, true, (76427/500000)⟩, ⟨69, false, (584587/1000000)⟩, ⟨357, false, (221819/500000)⟩, ⟨78, false, (222377/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35, 36, 37, 39, 40, 44, 47, 48, 49, 50, 51, 54, 59, 62, 63, 66, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [69, 26, 59], ⟨378, true, (153219/500000)⟩⟩, ⟨.polynomial 48, [17, 43, 63], ⟨156, true, (355249/1000000)⟩⟩, ⟨.polynomial 49, [1, 48], ⟨38, true, (43303/250000)⟩⟩, ⟨.polynomial 50, [2, 48], ⟨358, true, (86773/500000)⟩⟩, ⟨.polynomial 51, [9], ⟨123, true, (165911/500000)⟩⟩, ⟨.polynomial 53, [33], ⟨135, false, (42999/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 40, 88, 19, 3, 61], ⟨78, false, (444317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [17, 49, 32, 89, 88, 70, 37], ⟨179, true, (13063/100000)⟩⟩]
def state72 : List Endpoint := [⟨179, true, (13063/100000)⟩, ⟨78, false, (444317/1000000)⟩, ⟨135, false, (42999/50000)⟩, ⟨123, true, (165911/500000)⟩, ⟨358, true, (86773/500000)⟩, ⟨38, true, (43303/250000)⟩, ⟨156, true, (355249/1000000)⟩, ⟨378, true, (153219/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [63, 26, 15, 90, 65, 4], ⟨357, false, (442881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [64, 27, 16, 91, 65, 57], ⟨378, false, (210627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [65, 28, 17, 92, 65], ⟨578, false, (92259/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 69, 33, 36, 47, 54, 76], ⟨457, true, (17987/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 71, 92, 37, 18, 66], ⟨69, false, (583963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 72, 93, 38, 49, 1, 79], ⟨456, true, (2393/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 73, 94, 39, 93, 37], ⟨689, true, (181413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 34, 92, 44, 52, 24, 51], ⟨56, true, (38333/100000)⟩⟩]
def state73 : List Endpoint := [⟨56, true, (38333/100000)⟩, ⟨689, true, (181413/1000000)⟩, ⟨456, true, (2393/15625)⟩, ⟨69, false, (583963/1000000)⟩, ⟨457, true, (17987/125000)⟩, ⟨578, false, (92259/200000)⟩, ⟨378, false, (210627/500000)⟩, ⟨357, false, (442881/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 35, 93, 45, 92, 50, 4], ⟨567, true, (67541/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [69, 33, 38, 93, 94, 3, 49], ⟨467, true, (128319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [68, 3, 19, 32, 102, 53, 99], ⟨16, true, (40531/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [69, 42, 94, 21, 103, 54, 100], ⟨17, true, (1942/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [69, 52, 61, 39, 53, 85, 83], ⟨569, true, (39347/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 85, 45, 21, 54, 86, 84], ⟨579, true, (30927/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 20, 63, 92, 94, 88, 53], ⟨468, true, (124959/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [17, 39, 47, 57, 95, 89, 54], ⟨478, true, (101621/500000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (101621/500000)⟩, ⟨468, true, (124959/1000000)⟩, ⟨579, true, (30927/250000)⟩, ⟨569, true, (39347/200000)⟩, ⟨17, true, (1942/15625)⟩, ⟨16, true, (40531/200000)⟩, ⟨467, true, (128319/1000000)⟩, ⟨567, true, (67541/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [15, 7, 93, 94, 109, 61, 64], ⟨26, true, (153839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [16, 8, 94, 95, 33, 107], ⟨67, false, (124423/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [17, 9, 95, 96, 30, 65], ⟨236, true, (130229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 10, 96, 97, 98, 51], ⟨136, true, (90981/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 11, 97, 98, 22, 66], ⟨156, false, (35707/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 88, 55, 98, 37, 85], ⟨36, false, (367283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 89, 56, 99, 43, 37], ⟨67, true, (136517/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 90, 57, 100, 79, 20], ⟨568, false, (360773/1000000)⟩⟩]
def state75 : List Endpoint := [⟨568, false, (360773/1000000)⟩, ⟨67, true, (136517/1000000)⟩, ⟨36, false, (367283/1000000)⟩, ⟨156, false, (35707/62500)⟩, ⟨136, true, (90981/500000)⟩, ⟨236, true, (130229/1000000)⟩, ⟨67, false, (124423/500000)⟩, ⟨26, true, (153839/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨568, false, (360773/1000000)⟩, ⟨67, true, (136517/1000000)⟩, ⟨36, false, (367283/1000000)⟩, ⟨156, false, (35707/62500)⟩, ⟨136, true, (90981/500000)⟩, ⟨236, true, (130229/1000000)⟩, ⟨67, false, (124423/500000)⟩, ⟨26, true, (153839/1000000)⟩, ⟨478, true, (101621/500000)⟩, ⟨468, true, (124959/1000000)⟩, ⟨579, true, (30927/250000)⟩, ⟨569, true, (39347/200000)⟩, ⟨17, true, (1942/15625)⟩, ⟨16, true, (40531/200000)⟩, ⟨467, true, (128319/1000000)⟩, ⟨567, true, (67541/500000)⟩, ⟨56, true, (38333/100000)⟩, ⟨689, true, (181413/1000000)⟩, ⟨456, true, (2393/15625)⟩, ⟨69, false, (583963/1000000)⟩, ⟨457, true, (17987/125000)⟩, ⟨578, false, (92259/200000)⟩, ⟨378, false, (210627/500000)⟩, ⟨357, false, (442881/1000000)⟩, ⟨179, true, (13063/100000)⟩, ⟨78, false, (444317/1000000)⟩, ⟨135, false, (42999/50000)⟩, ⟨123, true, (165911/500000)⟩, ⟨358, true, (86773/500000)⟩, ⟨278, true, (172527/500000)⟩, ⟨258, true, (521497/1000000)⟩, ⟨235, true, (200479/500000)⟩, ⟨37, false, (57837/125000)⟩, ⟨35, true, (70997/100000)⟩, ⟨56, false, (552407/1000000)⟩, ⟨34, true, (124729/250000)⟩, ⟨568, true, (230877/1000000)⟩, ⟨37, true, (296171/1000000)⟩, ⟨46, true, (158461/1000000)⟩, ⟨157, true, (2549/20000)⟩, ⟨36, true, (14443/62500)⟩, ⟨346, true, (109367/1000000)⟩, ⟨256, true, (178503/1000000)⟩, ⟨789, true, (2159/12500)⟩, ⟨137, true, (21567/125000)⟩, ⟨59, true, (141901/1000000)⟩, ⟨25, true, (330863/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 55, 56, 59, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 62, 15, 39, 46, 84, 7], ⟨27, true, (36323/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 63, 16, 40, 32, 28, 6], ⟨237, true, (55491/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [5, 64, 17, 41, 5], ⟨157, false, (34323/100000)⟩⟩, ⟨.polynomial 54, [2, 85, 79], ⟨25, true, (82823/250000)⟩⟩, ⟨.polynomial 55, [87, 86, 24], ⟨45, true, (41237/125000)⟩⟩, ⟨.polynomial 82, [43, 85, 14], ⟨48, true, (18821/50000)⟩⟩, ⟨.polynomial 98, [22, 86, 42], ⟨58, true, (707207/1000000)⟩⟩, ⟨.polynomial 56, [20, 87, 68], ⟨18, true, (77731/200000)⟩⟩]
def state76 : List Endpoint := [⟨18, true, (77731/200000)⟩, ⟨58, true, (707207/1000000)⟩, ⟨48, true, (18821/50000)⟩, ⟨45, true, (41237/125000)⟩, ⟨25, true, (82823/250000)⟩, ⟨157, false, (34323/100000)⟩, ⟨237, true, (55491/250000)⟩, ⟨27, true, (36323/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 57, [9, 88, 67], ⟨78, true, (322517/1000000)⟩⟩, ⟨.polynomial 58, [14, 86, 50], ⟨234, true, (83149/250000)⟩⟩, ⟨.polynomial 84, [15, 52, 80], ⟨235, true, (100433/250000)⟩⟩, ⟨.polynomial 61, [81, 80, 26], ⟨357, true, (160541/500000)⟩⟩, ⟨.polynomial 62, [82, 80, 23], ⟨359, true, (76547/200000)⟩⟩, ⟨.polynomial 95, [57, 80, 37], ⟨139, true, (198083/500000)⟩⟩, ⟨.polynomial 63, [78, 28, 76], ⟨146, true, (314319/1000000)⟩⟩, ⟨.polynomial 86, [79, 23, 75], ⟨148, true, (194621/500000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (194621/500000)⟩, ⟨146, true, (314319/1000000)⟩, ⟨139, true, (198083/500000)⟩, ⟨359, true, (76547/200000)⟩, ⟨357, true, (160541/500000)⟩, ⟨235, true, (100433/250000)⟩, ⟨234, true, (83149/250000)⟩, ⟨78, true, (322517/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 64, [78, 40, 74], ⟨169, true, (31663/100000)⟩⟩, ⟨.polynomial 65, [77, 41, 60], ⟨189, true, (7927/20000)⟩⟩, ⟨.polynomial 99, [103, 13, 14, 53, 75], ⟨24, true, (11179/50000)⟩⟩, ⟨.polynomial 5, [12, 100, 64, 11, 73], ⟨15, true, (137959/1000000)⟩⟩, ⟨.polynomial 100, [9, 89, 18, 90, 43], ⟨236, true, (130969/1000000)⟩⟩, ⟨.polynomial 67, [17, 87, 16, 51, 76], ⟨245, true, (231433/1000000)⟩⟩, ⟨.polynomial 87, [55, 88, 17, 50, 77], ⟨345, true, (2813/20000)⟩⟩, ⟨.polynomial 68, [18, 86, 3, 88, 70], ⟨59, true, (142191/1000000)⟩⟩]
def state78 : List Endpoint := [⟨59, true, (142191/1000000)⟩, ⟨345, true, (2813/20000)⟩, ⟨245, true, (231433/1000000)⟩, ⟨236, true, (130969/1000000)⟩, ⟨15, true, (137959/1000000)⟩, ⟨24, true, (11179/50000)⟩, ⟨189, true, (7927/20000)⟩, ⟨169, true, (31663/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 102, [64, 83, 104, 93, 30], ⟨368, true, (121119/1000000)⟩⟩, ⟨.polynomial 70, [62, 84, 16, 94, 47], ⟨67, true, (136587/1000000)⟩⟩, ⟨.polynomial 72, [30, 108, 88, 59, 95, 6, 60], ⟨137, true, (86693/500000)⟩⟩, ⟨.polynomial 73, [86, 3, 44, 109, 85, 20, 61], ⟨789, true, (173541/1000000)⟩⟩, ⟨.polynomial 96, [91, 65, 14, 110, 15, 40, 54], ⟨79, true, (26037/200000)⟩⟩, ⟨.polynomial 74, [21, 104, 11, 28, 110, 58, 83], ⟨127, true, (2871/20000)⟩⟩, ⟨.polynomial 75, [8, 34, 48, 57, 107, 101, 79], ⟨256, true, (89831/500000)⟩⟩, ⟨.polynomial 90, [26, 6, 97, 71, 25, 101, 86], ⟨346, true, (55023/500000)⟩⟩]
def state79 : List Endpoint := [⟨346, true, (55023/500000)⟩, ⟨256, true, (89831/500000)⟩, ⟨127, true, (2871/20000)⟩, ⟨79, true, (26037/200000)⟩, ⟨789, true, (173541/1000000)⟩, ⟨137, true, (86693/500000)⟩, ⟨67, true, (136587/1000000)⟩, ⟨368, true, (121119/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨346, true, (55023/500000)⟩, ⟨256, true, (89831/500000)⟩, ⟨127, true, (2871/20000)⟩, ⟨79, true, (26037/200000)⟩, ⟨789, true, (173541/1000000)⟩, ⟨137, true, (86693/500000)⟩, ⟨67, true, (136587/1000000)⟩, ⟨368, true, (121119/1000000)⟩, ⟨59, true, (142191/1000000)⟩, ⟨345, true, (2813/20000)⟩, ⟨236, true, (130969/1000000)⟩, ⟨24, true, (11179/50000)⟩, ⟨189, true, (7927/20000)⟩, ⟨169, true, (31663/100000)⟩, ⟨148, true, (194621/500000)⟩, ⟨146, true, (314319/1000000)⟩, ⟨359, true, (76547/200000)⟩, ⟨357, true, (160541/500000)⟩, ⟨235, true, (100433/250000)⟩, ⟨234, true, (83149/250000)⟩, ⟨78, true, (322517/1000000)⟩, ⟨18, true, (77731/200000)⟩, ⟨58, true, (707207/1000000)⟩, ⟨45, true, (41237/125000)⟩, ⟨25, true, (82823/250000)⟩, ⟨157, false, (34323/100000)⟩, ⟨237, true, (55491/250000)⟩, ⟨27, true, (36323/250000)⟩, ⟨568, false, (360773/1000000)⟩, ⟨36, false, (367283/1000000)⟩, ⟨136, true, (90981/500000)⟩, ⟨26, true, (153839/1000000)⟩, ⟨579, true, (30927/250000)⟩, ⟨467, true, (128319/1000000)⟩, ⟨567, true, (67541/500000)⟩, ⟨456, true, (2393/15625)⟩, ⟨69, false, (583963/1000000)⟩, ⟨578, false, (92259/200000)⟩, ⟨357, false, (442881/1000000)⟩, ⟨78, false, (444317/1000000)⟩, ⟨123, true, (165911/500000)⟩, ⟨37, false, (57837/125000)⟩, ⟨35, true, (70997/100000)⟩, ⟨568, true, (230877/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 39, 42, 46, 47, 50, 51, 53, 55, 57, 59, 64, 65, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 24, [79, 7, 20, 67, 22, 66, 29], ⟨578, true, (58281/200000)⟩⟩, ⟨.polynomial 24, [80, 8, 21, 68, 23, 67, 38], ⟨36, true, (232017/1000000)⟩⟩, ⟨.polynomial 92, [23, 34, 14, 81, 80, 1, 53], ⟨157, true, (31957/250000)⟩⟩, ⟨.polynomial 101, [14, 46, 77, 25, 34, 66, 51], ⟨46, true, (159527/1000000)⟩⟩, ⟨.polynomial 30, [23, 63, 79, 70, 44, 37, 50], ⟨267, true, (17593/125000)⟩⟩, ⟨.polynomial 93, [87, 48, 23, 82, 29, 12, 59], ⟨268, true, (56451/500000)⟩⟩, ⟨.polynomial 31, [48, 62, 23, 83, 85, 13, 34], ⟨37, true, (148503/500000)⟩⟩, ⟨.polynomial 31, [49, 63, 24, 84, 86, 14, 48], ⟨568, true, (231581/1000000)⟩⟩]
def state80 : List Endpoint := [⟨568, true, (231581/1000000)⟩, ⟨37, true, (148503/500000)⟩, ⟨268, true, (56451/500000)⟩, ⟨267, true, (17593/125000)⟩, ⟨46, true, (159527/1000000)⟩, ⟨157, true, (31957/250000)⟩, ⟨36, true, (232017/1000000)⟩, ⟨578, true, (58281/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 97, [6, 4, 8], ⟨34, true, (50159/100000)⟩⟩, ⟨.polynomial 34, [63, 7, 76], ⟨56, false, (275739/500000)⟩⟩, ⟨.polynomial 35, [3, 89, 27], ⟨35, true, (44443/62500)⟩⟩, ⟨.polynomial 35, [65, 90, 28], ⟨37, false, (462413/1000000)⟩⟩, ⟨.polynomial 41, [18, 89, 68], ⟨78, true, (322587/1000000)⟩⟩, ⟨.polynomial 42, [19, 49, 68], ⟨79, false, (44297/125000)⟩⟩, ⟨.polynomial 79, [24, 88, 14], ⟨234, true, (66803/200000)⟩⟩, ⟨.polynomial 43, [25, 16, 82], ⟨235, true, (403631/1000000)⟩⟩]
def state81 : List Endpoint := [⟨235, true, (403631/1000000)⟩, ⟨234, true, (66803/200000)⟩, ⟨79, false, (44297/125000)⟩, ⟨78, true, (322587/1000000)⟩, ⟨37, false, (462413/1000000)⟩, ⟨35, true, (44443/62500)⟩, ⟨56, false, (275739/500000)⟩, ⟨34, true, (50159/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 44, [17, 10, 8], ⟨258, true, (104829/200000)⟩⟩, ⟨.polynomial 94, [12, 11, 73], ⟨278, true, (173323/500000)⟩⟩, ⟨.polynomial 45, [13, 90, 73], ⟨269, true, (40843/125000)⟩⟩, ⟨.polynomial 80, [19, 85, 52], ⟨347, true, (66273/200000)⟩⟩, ⟨.polynomial 81, [86, 27, 76], ⟨378, true, (307119/1000000)⟩⟩, ⟨.polynomial 48, [18, 55, 80], ⟨156, true, (35591/100000)⟩⟩, ⟨.polynomial 49, [1, 61], ⟨38, true, (5429/31250)⟩⟩, ⟨.polynomial 50, [2, 61], ⟨358, true, (174159/1000000)⟩⟩]
def state82 : List Endpoint := [⟨358, true, (174159/1000000)⟩, ⟨38, true, (5429/31250)⟩, ⟨156, true, (35591/100000)⟩, ⟨378, true, (307119/1000000)⟩, ⟨347, true, (66273/200000)⟩, ⟨269, true, (40843/125000)⟩, ⟨278, true, (173323/500000)⟩, ⟨258, true, (104829/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 51, [9], ⟨123, true, (66803/200000)⟩⟩, ⟨.polynomial 53, [34], ⟨135, false, (17187/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [80, 43, 105, 19, 3, 78], ⟨78, false, (443979/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [17, 61, 33, 106, 105, 87, 40], ⟨179, true, (16339/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [80, 27, 15, 107, 82, 4], ⟨357, false, (110607/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 28, 16, 108, 82, 74], ⟨378, false, (421249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [82, 29, 17, 109, 82], ⟨578, false, (115227/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [67, 86, 34, 37, 54, 66, 93], ⟨457, true, (144137/1000000)⟩⟩]
def state83 : List Endpoint := [⟨457, true, (144137/1000000)⟩, ⟨578, false, (115227/250000)⟩, ⟨378, false, (421249/1000000)⟩, ⟨357, false, (110607/250000)⟩, ⟨179, true, (16339/125000)⟩, ⟨78, false, (443979/1000000)⟩, ⟨135, false, (17187/20000)⟩, ⟨123, true, (66803/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 88, 109, 38, 18, 83], ⟨69, false, (72941/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 89, 110, 39, 56, 1, 96], ⟨456, true, (76667/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 90, 111, 40, 110, 38], ⟨689, true, (181723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [85, 35, 109, 45, 59, 24, 58], ⟨56, true, (383843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [86, 36, 110, 46, 109, 53, 4], ⟨567, true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [86, 34, 39, 110, 111, 3, 52], ⟨467, true, (128423/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [85, 3, 19, 32, 119, 59, 116], ⟨16, true, (40643/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [86, 43, 111, 21, 120, 60, 117], ⟨17, true, (12437/100000)⟩⟩]
def state84 : List Endpoint := [⟨17, true, (12437/100000)⟩, ⟨16, true, (40643/200000)⟩, ⟨467, true, (128423/1000000)⟩, ⟨567, true, (135287/1000000)⟩, ⟨56, true, (383843/1000000)⟩, ⟨689, true, (181723/1000000)⟩, ⟨456, true, (76667/500000)⟩, ⟨69, false, (72941/125000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨17, true, (12437/100000)⟩, ⟨16, true, (40643/200000)⟩, ⟨467, true, (128423/1000000)⟩, ⟨567, true, (135287/1000000)⟩, ⟨56, true, (383843/1000000)⟩, ⟨689, true, (181723/1000000)⟩, ⟨456, true, (76667/500000)⟩, ⟨69, false, (72941/125000)⟩, ⟨457, true, (144137/1000000)⟩, ⟨578, false, (115227/250000)⟩, ⟨378, false, (421249/1000000)⟩, ⟨357, false, (110607/250000)⟩, ⟨179, true, (16339/125000)⟩, ⟨78, false, (443979/1000000)⟩, ⟨135, false, (17187/20000)⟩, ⟨123, true, (66803/200000)⟩, ⟨358, true, (174159/1000000)⟩, ⟨156, true, (35591/100000)⟩, ⟨347, true, (66273/200000)⟩, ⟨278, true, (173323/500000)⟩, ⟨258, true, (104829/200000)⟩, ⟨235, true, (403631/1000000)⟩, ⟨78, true, (322587/1000000)⟩, ⟨37, false, (462413/1000000)⟩, ⟨35, true, (44443/62500)⟩, ⟨56, false, (275739/500000)⟩, ⟨34, true, (50159/100000)⟩, ⟨568, true, (231581/1000000)⟩, ⟨37, true, (148503/500000)⟩, ⟨46, true, (159527/1000000)⟩, ⟨157, true, (31957/250000)⟩, ⟨36, true, (232017/1000000)⟩, ⟨346, true, (55023/500000)⟩, ⟨256, true, (89831/500000)⟩, ⟨789, true, (173541/1000000)⟩, ⟨137, true, (86693/500000)⟩, ⟨368, true, (121119/1000000)⟩, ⟨59, true, (142191/1000000)⟩, ⟨148, true, (194621/500000)⟩, ⟨146, true, (314319/1000000)⟩, ⟨359, true, (76547/200000)⟩, ⟨357, true, (160541/500000)⟩, ⟨25, true, (82823/250000)⟩, ⟨157, false, (34323/100000)⟩, ⟨237, true, (55491/250000)⟩, ⟨27, true, (36323/250000)⟩, ⟨136, true, (90981/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 40, 41, 44, 45, 47, 48, 54, 55, 56, 57, 64, 65, 66, 67, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [49, 39, 46, 32, 40, 65, 63], ⟨569, true, (196901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 65, 36, 19, 41, 66, 64], ⟨579, true, (61871/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 19, 48, 72, 74, 68, 40], ⟨468, true, (125059/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [17, 33, 38, 44, 75, 69, 41], ⟨478, true, (40737/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [15, 7, 73, 74, 89, 46, 49], ⟨26, true, (154081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [16, 8, 74, 75, 28, 87], ⟨67, false, (248463/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [17, 9, 75, 76, 27, 50], ⟨236, true, (65751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 10, 76, 77, 78, 42], ⟨136, true, (182327/1000000)⟩⟩]
def state85 : List Endpoint := [⟨136, true, (182327/1000000)⟩, ⟨236, true, (65751/500000)⟩, ⟨67, false, (248463/1000000)⟩, ⟨26, true, (154081/1000000)⟩, ⟨478, true, (40737/200000)⟩, ⟨468, true, (125059/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨569, true, (196901/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 11, 77, 78, 22, 51], ⟨156, false, (285111/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 68, 45, 78, 32, 65], ⟨36, false, (183589/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 69, 46, 79, 38, 32], ⟨67, true, (34197/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 70, 47, 80, 59, 20], ⟨568, false, (22541/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 74, 15, 42, 54, 96, 7], ⟨27, true, (36389/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 75, 16, 43, 34, 28, 6], ⟨237, true, (223931/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [5, 76, 17, 44, 5], ⟨157, false, (68387/200000)⟩⟩, ⟨.polynomial 54, [2, 97, 91], ⟨25, true, (82889/250000)⟩⟩]
def state86 : List Endpoint := [⟨25, true, (82889/250000)⟩, ⟨157, false, (68387/200000)⟩, ⟨237, true, (223931/1000000)⟩, ⟨27, true, (36389/250000)⟩, ⟨568, false, (22541/62500)⟩, ⟨67, true, (34197/250000)⟩, ⟨36, false, (183589/500000)⟩, ⟨156, false, (285111/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 55, [99, 98, 24], ⟨45, true, (330137/1000000)⟩⟩, ⟨.polynomial 82, [46, 97, 14], ⟨48, true, (188793/500000)⟩⟩, ⟨.polynomial 98, [22, 98, 45], ⟨58, true, (88553/125000)⟩⟩, ⟨.polynomial 56, [20, 99, 80], ⟨18, true, (77843/200000)⟩⟩, ⟨.polynomial 57, [9, 100, 79], ⟨78, true, (80697/250000)⟩⟩, ⟨.polynomial 58, [14, 98, 53], ⟨234, true, (83637/250000)⟩⟩, ⟨.polynomial 84, [15, 55, 92], ⟨235, true, (101041/250000)⟩⟩, ⟨.polynomial 61, [93, 92, 26], ⟨357, true, (321287/1000000)⟩⟩]
def state87 : List Endpoint := [⟨357, true, (321287/1000000)⟩, ⟨235, true, (101041/250000)⟩, ⟨234, true, (83637/250000)⟩, ⟨78, true, (80697/250000)⟩, ⟨18, true, (77843/200000)⟩, ⟨58, true, (88553/125000)⟩, ⟨48, true, (188793/500000)⟩, ⟨45, true, (330137/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 62, [94, 92, 23], ⟨359, true, (382901/1000000)⟩⟩, ⟨.polynomial 95, [60, 92, 37], ⟨139, true, (198549/500000)⟩⟩, ⟨.polynomial 63, [90, 28, 88], ⟨146, true, (314423/1000000)⟩⟩, ⟨.polynomial 86, [91, 23, 87], ⟨148, true, (77937/200000)⟩⟩, ⟨.polynomial 64, [90, 40, 86], ⟨169, true, (39589/125000)⟩⟩, ⟨.polynomial 65, [89, 41, 63], ⟨189, true, (397253/1000000)⟩⟩, ⟨.polynomial 99, [115, 13, 14, 56, 87], ⟨24, true, (3512/15625)⟩⟩, ⟨.polynomial 5, [12, 112, 68, 11, 85], ⟨15, true, (34577/250000)⟩⟩]
def state88 : List Endpoint := [⟨15, true, (34577/250000)⟩, ⟨24, true, (3512/15625)⟩, ⟨189, true, (397253/1000000)⟩, ⟨169, true, (39589/125000)⟩, ⟨148, true, (77937/200000)⟩, ⟨146, true, (314423/1000000)⟩, ⟨139, true, (198549/500000)⟩, ⟨359, true, (382901/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨15, true, (34577/250000)⟩, ⟨24, true, (3512/15625)⟩, ⟨189, true, (397253/1000000)⟩, ⟨169, true, (39589/125000)⟩, ⟨148, true, (77937/200000)⟩, ⟨146, true, (314423/1000000)⟩, ⟨139, true, (198549/500000)⟩, ⟨359, true, (382901/1000000)⟩, ⟨357, true, (321287/1000000)⟩, ⟨235, true, (101041/250000)⟩, ⟨234, true, (83637/250000)⟩, ⟨78, true, (80697/250000)⟩, ⟨18, true, (77843/200000)⟩, ⟨58, true, (88553/125000)⟩, ⟨48, true, (188793/500000)⟩, ⟨45, true, (330137/1000000)⟩, ⟨25, true, (82889/250000)⟩, ⟨157, false, (68387/200000)⟩, ⟨237, true, (223931/1000000)⟩, ⟨27, true, (36389/250000)⟩, ⟨568, false, (22541/62500)⟩, ⟨36, false, (183589/500000)⟩, ⟨136, true, (182327/1000000)⟩, ⟨67, false, (248463/1000000)⟩, ⟨26, true, (154081/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨17, true, (12437/100000)⟩, ⟨467, true, (128423/1000000)⟩, ⟨567, true, (135287/1000000)⟩, ⟨689, true, (181723/1000000)⟩, ⟨456, true, (76667/500000)⟩, ⟨69, false, (72941/125000)⟩, ⟨578, false, (115227/250000)⟩, ⟨378, false, (421249/1000000)⟩, ⟨357, false, (110607/250000)⟩, ⟨78, false, (443979/1000000)⟩, ⟨135, false, (17187/20000)⟩, ⟨123, true, (66803/200000)⟩, ⟨358, true, (174159/1000000)⟩, ⟨278, true, (173323/500000)⟩, ⟨258, true, (104829/200000)⟩, ⟨37, false, (462413/1000000)⟩, ⟨35, true, (44443/62500)⟩, ⟨56, false, (275739/500000)⟩, ⟨568, true, (231581/1000000)⟩, ⟨37, true, (148503/500000)⟩, ⟨36, true, (232017/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 30, 32, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 51, 52, 55, 56, 57, 59, 60, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 100, [9, 68, 18, 69, 34], ⟨236, true, (132027/1000000)⟩⟩, ⟨.polynomial 67, [17, 67, 16, 41, 56], ⟨245, true, (116301/500000)⟩⟩, ⟨.polynomial 87, [44, 68, 17, 40, 57], ⟨345, true, (141047/1000000)⟩⟩, ⟨.polynomial 68, [18, 66, 3, 68, 50], ⟨59, true, (14237/100000)⟩⟩, ⟨.polynomial 102, [50, 63, 83, 72, 27], ⟨368, true, (60827/500000)⟩⟩, ⟨.polynomial 70, [50, 64, 16, 73, 38], ⟨67, true, (136833/1000000)⟩⟩, ⟨.polynomial 72, [28, 87, 68, 48, 74, 6, 49], ⟨137, true, (173987/1000000)⟩⟩, ⟨.polynomial 73, [66, 3, 36, 88, 65, 20, 50], ⟨789, true, (174121/1000000)⟩⟩]
def state89 : List Endpoint := [⟨789, true, (174121/1000000)⟩, ⟨137, true, (173987/1000000)⟩, ⟨67, true, (136833/1000000)⟩, ⟨368, true, (60827/500000)⟩, ⟨59, true, (14237/100000)⟩, ⟨345, true, (141047/1000000)⟩, ⟨245, true, (116301/500000)⟩, ⟨236, true, (132027/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 96, [71, 53, 14, 89, 15, 34, 44], ⟨79, true, (32633/250000)⟩⟩, ⟨.polynomial 74, [21, 83, 11, 28, 89, 48, 63], ⟨127, true, (9003/62500)⟩⟩, ⟨.polynomial 75, [8, 32, 40, 47, 86, 80, 59], ⟨256, true, (90227/500000)⟩⟩, ⟨.polynomial 90, [26, 6, 77, 57, 25, 80, 66], ⟨346, true, (110503/1000000)⟩⟩, ⟨.polynomial 24, [93, 7, 23, 81, 25, 80, 33], ⟨578, true, (292001/1000000)⟩⟩, ⟨.polynomial 24, [94, 8, 24, 82, 26, 81, 45], ⟨36, true, (11631/50000)⟩⟩, ⟨.polynomial 92, [26, 39, 16, 95, 94, 1, 68], ⟨157, true, (128081/1000000)⟩⟩, ⟨.polynomial 101, [16, 59, 91, 28, 39, 81, 66], ⟨46, true, (32043/200000)⟩⟩]
def state90 : List Endpoint := [⟨46, true, (32043/200000)⟩, ⟨157, true, (128081/1000000)⟩, ⟨36, true, (11631/50000)⟩, ⟨578, true, (292001/1000000)⟩, ⟨346, true, (110503/1000000)⟩, ⟨256, true, (90227/500000)⟩, ⟨127, true, (9003/62500)⟩, ⟨79, true, (32633/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 30, [26, 78, 93, 84, 53, 43, 65], ⟨267, true, (2208/15625)⟩⟩, ⟨.polynomial 93, [101, 61, 26, 96, 33, 12, 74], ⟨268, true, (56737/500000)⟩⟩, ⟨.polynomial 31, [60, 77, 26, 97, 99, 13, 38], ⟨37, true, (297581/1000000)⟩⟩, ⟨.polynomial 31, [61, 78, 27, 98, 100, 14, 60], ⟨568, true, (232097/1000000)⟩⟩, ⟨.polynomial 34, [77, 6, 89], ⟨56, false, (4407/8000)⟩⟩, ⟨.polynomial 35, [2, 102, 29], ⟨35, true, (177967/250000)⟩⟩, ⟨.polynomial 35, [79, 103, 30], ⟨37, false, (7222/15625)⟩⟩, ⟨.polynomial 41, [17, 102, 82], ⟨78, true, (322833/1000000)⟩⟩]
def state91 : List Endpoint := [⟨78, true, (322833/1000000)⟩, ⟨37, false, (7222/15625)⟩, ⟨35, true, (177967/250000)⟩, ⟨56, false, (4407/8000)⟩, ⟨568, true, (232097/1000000)⟩, ⟨37, true, (297581/1000000)⟩, ⟨268, true, (56737/500000)⟩, ⟨267, true, (2208/15625)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨78, true, (322833/1000000)⟩, ⟨37, false, (7222/15625)⟩, ⟨35, true, (177967/250000)⟩, ⟨56, false, (4407/8000)⟩, ⟨568, true, (232097/1000000)⟩, ⟨37, true, (297581/1000000)⟩, ⟨268, true, (56737/500000)⟩, ⟨267, true, (2208/15625)⟩, ⟨46, true, (32043/200000)⟩, ⟨157, true, (128081/1000000)⟩, ⟨36, true, (11631/50000)⟩, ⟨578, true, (292001/1000000)⟩, ⟨346, true, (110503/1000000)⟩, ⟨256, true, (90227/500000)⟩, ⟨127, true, (9003/62500)⟩, ⟨79, true, (32633/250000)⟩, ⟨789, true, (174121/1000000)⟩, ⟨137, true, (173987/1000000)⟩, ⟨67, true, (136833/1000000)⟩, ⟨368, true, (60827/500000)⟩, ⟨345, true, (141047/1000000)⟩, ⟨236, true, (132027/1000000)⟩, ⟨169, true, (39589/125000)⟩, ⟨148, true, (77937/200000)⟩, ⟨146, true, (314423/1000000)⟩, ⟨359, true, (382901/1000000)⟩, ⟨357, true, (321287/1000000)⟩, ⟨18, true, (77843/200000)⟩, ⟨45, true, (330137/1000000)⟩, ⟨25, true, (82889/250000)⟩, ⟨157, false, (68387/200000)⟩, ⟨237, true, (223931/1000000)⟩, ⟨27, true, (36389/250000)⟩, ⟨136, true, (182327/1000000)⟩, ⟨467, true, (128423/1000000)⟩, ⟨567, true, (135287/1000000)⟩, ⟨456, true, (76667/500000)⟩, ⟨69, false, (72941/125000)⟩, ⟨357, false, (110607/250000)⟩, ⟨78, false, (443979/1000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10402022333/12600200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 28, 29, 31, 32, 36, 39, 40, 41, 42, 43, 46, 51, 52, 54, 55, 58, 59, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 79, [21, 67, 12], ⟨234, true, (33553/100000)⟩⟩, ⟨.polynomial 43, [22, 14, 61], ⟨235, true, (405481/1000000)⟩⟩, ⟨.polynomial 44, [15, 8, 6], ⟨258, true, (21041/40000)⟩⟩, ⟨.polynomial 45, [10, 68, 52], ⟨269, true, (20457/62500)⟩⟩, ⟨.polynomial 80, [16, 63, 38], ⟨347, true, (165963/500000)⟩⟩, ⟨.polynomial 81, [64, 24, 55], ⟨378, true, (153827/500000)⟩⟩, ⟨.polynomial 48, [15, 41, 59], ⟨156, true, (22273/62500)⟩⟩, ⟨.polynomial 49, [1, 46], ⟨38, true, (174133/1000000)⟩⟩]
def state92 : List Endpoint := [⟨38, true, (174133/1000000)⟩, ⟨156, true, (22273/62500)⟩, ⟨378, true, (153827/500000)⟩, ⟨347, true, (165963/500000)⟩, ⟨269, true, (20457/62500)⟩, ⟨258, true, (21041/40000)⟩, ⟨235, true, (405481/1000000)⟩, ⟨234, true, (33553/100000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 50, [2, 46], ⟨358, true, (174599/1000000)⟩⟩, ⟨.polynomial 51, [8], ⟨123, true, (33553/100000)⟩⟩, ⟨.polynomial 53, [30], ⟨135, false, (858953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 37, 83, 16, 3, 57], ⟨78, false, (443731/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [15, 47, 30, 84, 83, 66, 34], ⟨179, true, (130767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [59, 24, 13, 85, 61, 4], ⟨357, false, (55267/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [60, 25, 14, 86, 61, 54], ⟨378, false, (84249/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [61, 26, 15, 87, 61], ⟨578, false, (230331/500000)⟩⟩]
def state93 : List Endpoint := [⟨578, false, (230331/500000)⟩, ⟨378, false, (84249/200000)⟩, ⟨357, false, (55267/125000)⟩, ⟨179, true, (130767/1000000)⟩, ⟨78, false, (443731/1000000)⟩, ⟨135, false, (858953/1000000)⟩, ⟨123, true, (33553/100000)⟩, ⟨358, true, (174599/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 65, 31, 34, 44, 52, 72], ⟨457, true, (14429/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 67, 87, 35, 45, 0, 74], ⟨456, true, (3069/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 68, 88, 36, 87, 34], ⟨689, true, (90973/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 31, 86, 40, 48, 21, 47], ⟨56, true, (96041/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 32, 87, 41, 86, 46, 3], ⟨567, true, (33857/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [64, 30, 35, 87, 88, 3, 45], ⟨467, true, (128491/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 3, 18, 28, 96, 49, 93], ⟨16, true, (6363/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [64, 47, 56, 35, 48, 79, 77], ⟨569, true, (39399/200000)⟩⟩]
def state94 : List Endpoint := [⟨569, true, (39399/200000)⟩, ⟨16, true, (6363/31250)⟩, ⟨467, true, (128491/1000000)⟩, ⟨567, true, (33857/250000)⟩, ⟨56, true, (96041/250000)⟩, ⟨689, true, (90973/500000)⟩, ⟨456, true, (3069/20000)⟩, ⟨457, true, (14429/100000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 79, 41, 19, 49, 80, 78], ⟨579, true, (123759/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [14, 18, 58, 85, 87, 82, 48], ⟨468, true, (62561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 35, 43, 52, 88, 83, 49], ⟨478, true, (203973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [13, 6, 86, 87, 102, 56, 59], ⟨26, true, (154233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [14, 7, 87, 88, 29, 100], ⟨67, false, (248203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [15, 8, 88, 89, 27, 60], ⟨236, true, (16549/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 9, 89, 90, 91, 47], ⟨136, true, (91287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [17, 10, 90, 91, 20, 61], ⟨156, false, (71191/125000)⟩⟩]
def state95 : List Endpoint := [⟨156, false, (71191/125000)⟩, ⟨136, true, (91287/500000)⟩, ⟨236, true, (16549/125000)⟩, ⟨67, false, (248203/1000000)⟩, ⟨26, true, (154233/1000000)⟩, ⟨478, true, (203973/1000000)⟩, ⟨468, true, (62561/500000)⟩, ⟨579, true, (123759/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨156, false, (71191/125000)⟩, ⟨136, true, (91287/500000)⟩, ⟨236, true, (16549/125000)⟩, ⟨67, false, (248203/1000000)⟩, ⟨26, true, (154233/1000000)⟩, ⟨478, true, (203973/1000000)⟩, ⟨468, true, (62561/500000)⟩, ⟨579, true, (123759/1000000)⟩, ⟨569, true, (39399/200000)⟩, ⟨16, true, (6363/31250)⟩, ⟨467, true, (128491/1000000)⟩, ⟨567, true, (33857/250000)⟩, ⟨56, true, (96041/250000)⟩, ⟨456, true, (3069/20000)⟩, ⟨457, true, (14429/100000)⟩, ⟨578, false, (230331/500000)⟩, ⟨378, false, (84249/200000)⟩, ⟨179, true, (130767/1000000)⟩, ⟨123, true, (33553/100000)⟩, ⟨358, true, (174599/1000000)⟩, ⟨258, true, (21041/40000)⟩, ⟨78, true, (322833/1000000)⟩, ⟨37, false, (7222/15625)⟩, ⟨35, true, (177967/250000)⟩, ⟨568, true, (232097/1000000)⟩, ⟨37, true, (297581/1000000)⟩, ⟨46, true, (32043/200000)⟩, ⟨157, true, (128081/1000000)⟩, ⟨36, true, (11631/50000)⟩, ⟨578, true, (292001/1000000)⟩, ⟨346, true, (110503/1000000)⟩, ⟨256, true, (90227/500000)⟩, ⟨789, true, (174121/1000000)⟩, ⟨368, true, (60827/500000)⟩, ⟨25, true, (82889/250000)⟩, ⟨358, false, (92793/200000)⟩, ⟨134, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (95269737963/200000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 29, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 48, 51, 61, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [16, 42, 33, 49, 22, 39], ⟨36, false, (3671/10000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [17, 43, 34, 50, 26, 22], ⟨67, true, (136971/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [18, 44, 35, 51, 37, 17], ⟨568, false, (18029/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 48, 14, 30, 37, 67, 7], ⟨27, true, (5829/40000)⟩⟩, ⟨.polynomial 54, [0, 66, 60], ⟨25, true, (13269/40000)⟩⟩, ⟨.polynomial 55, [68, 67, 19], ⟨45, true, (33029/100000)⟩⟩, ⟨.polynomial 82, [32, 66, 12], ⟨48, true, (378337/1000000)⟩⟩, ⟨.polynomial 98, [19, 67, 31], ⟨58, true, (709261/1000000)⟩⟩]
def state96 : List Endpoint := [⟨58, true, (709261/1000000)⟩, ⟨48, true, (378337/1000000)⟩, ⟨45, true, (33029/100000)⟩, ⟨25, true, (13269/40000)⟩, ⟨27, true, (5829/40000)⟩, ⟨568, false, (18029/50000)⟩, ⟨67, true, (136971/1000000)⟩, ⟨36, false, (3671/10000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 56, [17, 68, 52], ⟨18, true, (24351/62500)⟩⟩, ⟨.polynomial 57, [7, 69, 51], ⟨78, true, (322971/1000000)⟩⟩, ⟨.polynomial 58, [12, 67, 40], ⟨234, true, (67179/200000)⟩⟩, ⟨.polynomial 84, [13, 42, 61], ⟨235, true, (202923/500000)⟩⟩, ⟨.polynomial 103, [68, 67, 19], ⟨259, true, (309759/1000000)⟩⟩, ⟨.polynomial 61, [63, 62, 24], ⟨357, true, (80357/250000)⟩⟩, ⟨.polynomial 62, [64, 62, 22], ⟨359, true, (76599/200000)⟩⟩, ⟨.polynomial 63, [61, 25, 60], ⟨146, true, (314491/1000000)⟩⟩]
def state97 : List Endpoint := [⟨146, true, (314491/1000000)⟩, ⟨359, true, (76599/200000)⟩, ⟨357, true, (80357/250000)⟩, ⟨259, true, (309759/1000000)⟩, ⟨235, true, (202923/500000)⟩, ⟨234, true, (67179/200000)⟩, ⟨78, true, (322971/1000000)⟩, ⟨18, true, (24351/62500)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 86, [62, 21, 59], ⟨148, true, (389973/1000000)⟩⟩, ⟨.polynomial 65, [60, 34, 49], ⟨189, true, (6217/15625)⟩⟩, ⟨.polynomial 67, [13, 65, 12, 38, 56], ⟨245, true, (233419/1000000)⟩⟩, ⟨.polynomial 87, [42, 66, 13, 38, 57], ⟨345, true, (70663/500000)⟩⟩, ⟨.polynomial 102, [48, 62, 80, 69, 23], ⟨368, true, (122007/1000000)⟩⟩, ⟨.polynomial 70, [46, 63, 11, 70, 37], ⟨67, true, (137001/1000000)⟩⟩, ⟨.polynomial 71, [8, 64, 71, 51, 38], ⟨567, true, (135429/1000000)⟩⟩, ⟨.polynomial 75, [4, 24, 36, 41, 80, 74, 59], ⟨256, true, (180999/1000000)⟩⟩]
def state98 : List Endpoint := [⟨256, true, (180999/1000000)⟩, ⟨567, true, (135429/1000000)⟩, ⟨67, true, (137001/1000000)⟩, ⟨368, true, (122007/1000000)⟩, ⟨345, true, (70663/500000)⟩, ⟨245, true, (233419/1000000)⟩, ⟨189, true, (6217/15625)⟩, ⟨148, true, (389973/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨256, true, (180999/1000000)⟩, ⟨567, true, (135429/1000000)⟩, ⟨67, true, (137001/1000000)⟩, ⟨368, true, (122007/1000000)⟩, ⟨345, true, (70663/500000)⟩, ⟨189, true, (6217/15625)⟩, ⟨148, true, (389973/1000000)⟩, ⟨146, true, (314491/1000000)⟩, ⟨359, true, (76599/200000)⟩, ⟨357, true, (80357/250000)⟩, ⟨259, true, (309759/1000000)⟩, ⟨235, true, (202923/500000)⟩, ⟨234, true, (67179/200000)⟩, ⟨78, true, (322971/1000000)⟩, ⟨18, true, (24351/62500)⟩, ⟨58, true, (709261/1000000)⟩, ⟨48, true, (378337/1000000)⟩, ⟨45, true, (33029/100000)⟩, ⟨25, true, (13269/40000)⟩, ⟨568, false, (18029/50000)⟩, ⟨36, false, (3671/10000)⟩, ⟨136, true, (91287/500000)⟩, ⟨579, true, (123759/1000000)⟩, ⟨467, true, (128491/1000000)⟩, ⟨56, true, (96041/250000)⟩, ⟨578, false, (230331/500000)⟩, ⟨123, true, (33553/100000)⟩, ⟨37, false, (7222/15625)⟩, ⟨35, true, (177967/250000)⟩, ⟨568, true, (232097/1000000)⟩, ⟨36, true, (11631/50000)⟩, ⟨134, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 31, 34, 36, 39, 42, 46, 47, 48, 52, 60, 61, 62, 64, 65, 66, 69, 71, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 89] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 90, [17, 3, 38, 30, 16, 40, 33], ⟨346, true, (110801/1000000)⟩⟩, ⟨.polynomial 24, [51, 4, 14, 41, 16, 40, 21], ⟨578, true, (292411/1000000)⟩⟩, ⟨.polynomial 24, [52, 5, 15, 42, 17, 41, 27], ⟨36, true, (233021/1000000)⟩⟩, ⟨.polynomial 92, [17, 25, 8, 53, 52, 1, 35], ⟨157, true, (2004/15625)⟩⟩, ⟨.polynomial 30, [16, 41, 50, 43, 30, 27, 35], ⟨267, true, (141703/1000000)⟩⟩, ⟨.polynomial 93, [56, 34, 16, 53, 23, 8, 39], ⟨268, true, (14233/125000)⟩⟩, ⟨.polynomial 31, [34, 42, 15, 54, 56, 9, 25], ⟨37, true, (297973/1000000)⟩⟩, ⟨.polynomial 31, [35, 43, 16, 55, 57, 10, 34], ⟨568, true, (29057/125000)⟩⟩]
def state99 : List Endpoint := [⟨568, true, (29057/125000)⟩, ⟨37, true, (297973/1000000)⟩, ⟨268, true, (14233/125000)⟩, ⟨267, true, (141703/1000000)⟩, ⟨157, true, (2004/15625)⟩, ⟨36, true, (233021/1000000)⟩, ⟨578, true, (292411/1000000)⟩, ⟨346, true, (110801/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 35, [1, 58, 17], ⟨35, true, (712401/1000000)⟩⟩, ⟨.polynomial 78, [33, 57, 1], ⟨58, true, (35481/50000)⟩⟩, ⟨.polynomial 41, [12, 58, 46], ⟨78, true, (323001/1000000)⟩⟩, ⟨.polynomial 44, [11, 5, 3], ⟨258, true, (527319/1000000)⟩⟩, ⟨.polynomial 45, [7, 56, 47], ⟨269, true, (327703/1000000)⟩⟩, ⟨.polynomial 46, [53, 52, 14], ⟨357, true, (321429/1000000)⟩⟩, ⟨.polynomial 48, [10, 15, 51], ⟨156, true, (71337/200000)⟩⟩, ⟨.polynomial 53, [19], ⟨135, false, (429337/500000)⟩⟩]
def state100 : List Endpoint := [⟨135, false, (429337/500000)⟩, ⟨156, true, (71337/200000)⟩, ⟨357, true, (321429/1000000)⟩, ⟨269, true, (327703/1000000)⟩, ⟨258, true, (527319/1000000)⟩, ⟨78, true, (323001/1000000)⟩, ⟨58, true, (35481/50000)⟩, ⟨35, true, (712401/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨135, false, (429337/500000)⟩, ⟨156, true, (71337/200000)⟩, ⟨357, true, (321429/1000000)⟩, ⟨269, true, (327703/1000000)⟩, ⟨258, true, (527319/1000000)⟩, ⟨78, true, (323001/1000000)⟩, ⟨58, true, (35481/50000)⟩, ⟨35, true, (712401/1000000)⟩, ⟨568, true, (29057/125000)⟩, ⟨36, true, (233021/1000000)⟩, ⟨346, true, (110801/1000000)⟩, ⟨148, true, (389973/1000000)⟩, ⟨146, true, (314491/1000000)⟩, ⟨359, true, (76599/200000)⟩, ⟨259, true, (309759/1000000)⟩, ⟨18, true, (24351/62500)⟩, ⟨136, true, (91287/500000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 22, 23, 24, 26, 30, 37, 54, 56, 57, 58, 59, 61, 63] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [0, 1, 16, 18, 19, 17, 11], ⟨468, true, (31291/250000)⟩⟩]
def state101 : List Endpoint := [⟨468, true, (31291/250000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-712401/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-35481/50000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-24351/62500),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-527319/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-309759/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-76599/200000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-31291/250000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-110801/1000000),[])]
def factor10 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-314491/1000000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-233021/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-323001/1000000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-327703/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-321429/1000000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-29057/125000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor21 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (712401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((712401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (35481/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((35481/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (24351/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((24351/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (527319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((527319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (309759/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((309759/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨359, true, (76599/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((76599/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (31291/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((31291/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (110801/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((110801/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (314491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((314491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (233021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((233021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (323001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((323001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (327703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((327703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (321429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((321429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (29057/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((29057/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(483811/1000000)), ((31/251),(221177/500000)), ((2793/5000),(220/251)), ((109959/200000),(220/251)), ((109959/200000),(220/251)), ((109959/200000),(220/251)), ((233229/500000),(729471/1000000)), ((255667/1000000),(515437/1000000)), ((43301/200000),(549539/1000000)), ((450093/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(106911/250000)), ((31/251),(987/2000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(486879/1000000)), ((31/251),(446401/1000000)), ((69291/125000),(220/251)), ((547277/1000000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((89223/200000),(3409/4000)), ((43301/200000),(28289/50000)), ((43301/200000),(576999/1000000)), ((1371/3125),(156699/200000)), ((163501/200000),1), ((31/251),(217409/500000)), ((31/251),(987/2000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(69291/125000)⟩, ⟨1,11,false,(217409/500000)⟩, ⟨2,0,false,(486879/1000000)⟩, ⟨3,1,false,(231877/500000)⟩, ⟨4,1,false,(446401/1000000)⟩, ⟨5,12,false,(35421/62500)⟩, ⟨6,3,true,(547277/1000000)⟩, ⟨7,12,false,(987/2000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(486879/1000000)), ((31/251),(446401/1000000)), ((69291/125000),(220/251)), ((547277/1000000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((56401/125000),(156699/200000)), ((54771/250000),(140501/250000)), ((43301/200000),(277533/500000)), ((223253/500000),(156699/200000)), ((163501/200000),1), ((31/251),(217409/500000)), ((31/251),(987/2000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,6,false,(833777/1000000)⟩, ⟨9,6,false,(207451/250000)⟩, ⟨10,7,false,(140501/250000)⟩, ⟨11,6,false,(156699/200000)⟩, ⟨12,7,true,(54771/250000)⟩, ⟨13,9,true,(223253/500000)⟩, ⟨14,6,true,(56401/125000)⟩, ⟨15,8,false,(277533/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(483811/1000000)), ((31/251),(446401/1000000)), ((5567/10000),(220/251)), ((547277/1000000),(220/251)), ((547277/1000000),(220/251)), ((547277/1000000),(220/251)), ((56401/125000),(153161/200000)), ((54771/250000),(140501/250000)), ((43301/200000),(137543/250000)), ((112111/250000),(156699/200000)), ((163501/200000),1), ((31/251),(428423/1000000)), ((31/251),(987/2000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨16,6,false,(153161/200000)⟩, ⟨17,5,true,(547277/1000000)⟩, ⟨18,4,true,(547277/1000000)⟩, ⟨19,9,true,(112111/250000)⟩, ⟨20,8,false,(137543/250000)⟩, ⟨0,2,true,(5567/10000)⟩, ⟨1,11,false,(428423/1000000)⟩, ⟨21,0,false,(483811/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(483811/1000000)), ((31/251),(110697/250000)), ((5567/10000),(220/251)), ((13717/25000),(220/251)), ((13717/25000),(220/251)), ((13717/25000),(220/251)), ((56401/125000),(745047/1000000)), ((14803/62500),(107239/200000)), ((43301/200000),(137543/250000)), ((89957/200000),(156699/200000)), ((163501/200000),1), ((31/251),(428423/1000000)), ((31/251),(987/2000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨4,1,false,(110697/250000)⟩, ⟨6,3,true,(13717/25000)⟩, ⟨22,7,false,(107239/200000)⟩, ⟨12,7,true,(14803/62500)⟩, ⟨16,6,false,(745047/1000000)⟩, ⟨17,5,true,(13717/25000)⟩, ⟨18,4,true,(13717/25000)⟩, ⟨19,9,true,(89957/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(483811/1000000)), ((31/251),(221177/500000)), ((2793/5000),(220/251)), ((109959/200000),(220/251)), ((13717/25000),(220/251)), ((13717/25000),(220/251)), ((233229/500000),(745047/1000000)), ((255667/1000000),(515437/1000000)), ((43301/200000),(10993/20000)), ((89957/200000),(156699/200000)), ((163501/200000),1), ((31/251),(106911/250000)), ((31/251),(987/2000)), ((163501/200000),1)]
def cutGroup4 : List Cut := [⟨20,8,false,(10993/20000)⟩, ⟨0,2,true,(2793/5000)⟩, ⟨1,11,false,(106911/250000)⟩, ⟨4,1,false,(221177/500000)⟩, ⟨6,3,true,(109959/200000)⟩, ⟨22,6,true,(233229/500000)⟩, ⟨22,7,false,(515437/1000000)⟩, ⟨12,7,true,(255667/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨16,6,false,(729471/1000000)⟩, ⟨17,5,true,(109959/200000)⟩, ⟨18,4,true,(109959/200000)⟩, ⟨19,9,true,(450093/1000000)⟩, ⟨20,8,false,(549539/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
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
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  exact coordinate_bounds p hbox hs hstate101


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,2) false, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-3226687685469/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3774732527861/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3270616253529/25100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4311512733/200000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33214797/1575025000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-63173789399/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-143715084711/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((20507869217739/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((3328700141/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-123015816903/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-86493061/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-8982564559/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2114517850819/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((696840745677/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-29053538343/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,0,9) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (66322094783/100400000000)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (66858952783/100400000000)⟩, ⟨138, false, (196334208173/313750000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (39253043693/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (144704451410769/251000000000000)⟩, ⟨49, false, (10380609021/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (6446909398069/10040000000000)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52164533391/63001000000)⟩, ⟨25, false, (81875662747703/125500000000000)⟩, ⟨24, false, (82518246247703/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4364165261101/12550000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (63173789399/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (2219590979/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (66322094783/100400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((66322094783/100400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (94712731911/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((94712731911/200000000000))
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
    cap_seed hs (3,1,9) false (66858952783/100400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66858952783/100400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (196334208173/313750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((196334208173/313750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (22258270271/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((22258270271/50000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10380609021/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10380609021/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25920978237/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25920978237/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,6,9) true (39253043693/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((39253043693/63001000000))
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
    cap_seed hs (0,5,6) false (144704451410769/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((144704451410769/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10380609021/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10380609021/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6446909398069/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6446909398069/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (2262180569/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((2262180569/5000000000))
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
    cap_seed hs (0,3,4) true (52164533391/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52164533391/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81875662747703/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81875662747703/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (82518246247703/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((82518246247703/125500000000000))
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
    floor_seed hs (5,1,8) true (4364165261101/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4364165261101/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (63173789399/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-63173789399/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (109959/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-109959/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (2219590979/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2219590979/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (-1,[367, 15]), (1,[137, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 5 7 8
def clause : Clause := [[(-1,[57, 368]), (1,[578, 36]), (-1,[78, 356]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 0 3 6 7
def clause : Clause := [[(-1,[36, 178]), (-1,[367, 18]), (1,[67, 138]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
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
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (-1,[367, 578]), (1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 7 0 1 8 9
def clause : Clause := [[(-1,[18, 279]), (-1,[189, 27]), (1,[89, 127]), (-1,[19, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 7 0 1 6 8
def clause : Clause := [[(1,[16, 378]), (-1,[168, 37]), (-1,[68, 137]), (-1,[18, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 7 8 3 5 6 9
def clause : Clause := [[(-1,[356, 789]), (1,[569, 378]), (-1,[369, 578]), (-1,[359, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (-1,[367, 568]), (1,[368, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(1,[67, 689]), (-1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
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
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 82, 55], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [20, 83, 77], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [69, 68, 37], ⟨128, true, (312347/1000000)⟩⟩, ⟨.polynomial 3, [95, 86, 92, 90, 30], ⟨13, true, (28047/250000)⟩⟩, ⟨.polynomial 4, [96, 85, 94, 90, 29], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [92, 81, 91, 87, 24], ⟨37, true, (230777/1000000)⟩⟩, ⟨.polynomial 6, [87, 84, 86, 85, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [89, 82, 87, 83, 26], ⟨79, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨37, true, (230777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (28047/250000)⟩, ⟨128, true, (312347/1000000)⟩, ⟨578, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 78, 97, 82, 36], ⟨123, true, (4689/40000)⟩⟩, ⟨.polynomial 9, [71, 62, 67, 66, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [67, 59, 66, 62, 15], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [4, 66, 93, 68, 36], ⟨157, true, (53249/500000)⟩⟩, ⟨.polynomial 12, [99, 50, 5, 66, 19], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 13, [95, 3, 94, 68, 38], ⟨578, true, (116447/500000)⟩⟩, ⟨.polynomial 14, [95, 57, 1, 58, 37], ⟨589, true, (115937/1000000)⟩⟩, ⟨.polynomial 15, [11, 53, 93, 72, 18], ⟨15, true, (28147/250000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (28147/250000)⟩, ⟨589, true, (115937/1000000)⟩, ⟨578, true, (116447/500000)⟩, ⟨59, true, (53249/500000)⟩, ⟨157, true, (53249/500000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (4689/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 49, 13, 58, 18], ⟨127, true, (106481/1000000)⟩⟩, ⟨.polynomial 17, [99, 82, 93, 85, 15], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 18, [102, 73, 100, 77, 17], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 19, [96, 50, 94, 54, 37], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 20, [98, 5, 95, 58, 20], ⟨59, true, (114027/1000000)⟩⟩, ⟨.polynomial 21, [10, 103, 57, 108, 72, 5, 41], ⟨137, true, (299/2000)⟩⟩, ⟨.polynomial 22, [52, 1, 2, 104, 51, 103, 42], ⟨789, true, (37433/250000)⟩⟩, ⟨.polynomial 23, [105, 94, 9, 115, 99, 96, 42], ⟨237, true, (30847/250000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (30847/250000)⟩, ⟨789, true, (37433/250000)⟩, ⟨137, true, (299/2000)⟩, ⟨59, true, (114027/1000000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨127, true, (106481/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [59, 115, 101, 94, 103, 93, 36], ⟨16, true, (17701/125000)⟩⟩, ⟨.polynomial 25, [110, 91, 69, 113, 106, 94, 47], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 26, [108, 76, 102, 82, 107, 77, 24], ⟨36, true, (196509/1000000)⟩⟩, ⟨.polynomial 27, [119, 72, 114, 96, 117, 87, 41], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 28, [1, 61, 79, 107, 22, 63, 32], ⟨67, true, (52483/500000)⟩⟩, ⟨.polynomial 29, [89, 62, 80, 70, 88, 64, 33], ⟨467, true, (387/4000)⟩⟩, ⟨.polynomial 30, [86, 63, 81, 69, 85, 65, 34], ⟨567, true, (53483/500000)⟩⟩, ⟨.polynomial 31, [87, 62, 80, 70, 85, 66, 35], ⟨569, true, (134609/1000000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (134609/1000000)⟩, ⟨567, true, (53483/500000)⟩, ⟨467, true, (387/4000)⟩, ⟨67, true, (52483/500000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (17701/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨569, true, (134609/1000000)⟩, ⟨567, true, (53483/500000)⟩, ⟨467, true, (387/4000)⟩, ⟨67, true, (52483/500000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (17701/125000)⟩, ⟨237, true, (30847/250000)⟩, ⟨789, true, (37433/250000)⟩, ⟨137, true, (299/2000)⟩, ⟨59, true, (114027/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨127, true, (106481/1000000)⟩, ⟨15, true, (28147/250000)⟩, ⟨578, true, (116447/500000)⟩, ⟨157, true, (53249/500000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨123, true, (4689/40000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (230777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨37, false, (100899/200000)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨139, false, (66858952783/100400000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (39253043693/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (144704451410769/251000000000000)⟩, ⟨49, false, (10380609021/12600200000)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52164533391/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 23, 24, 26, 27, 31, 33, 35, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 106, 107, 109, 110, 113, 114, 116, 119, 121, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 50, 75, 62, 19, 2, 28], ⟨267, true, (50439/500000)⟩⟩, ⟨.polynomial 33, [86, 46, 64, 81, 84, 62, 24], ⟨568, true, (196509/1000000)⟩⟩, ⟨.polynomial 34, [71, 48, 59, 60, 70, 53, 29], ⟨479, true, (19969/200000)⟩⟩, ⟨.polynomial 35, [16, 86, 76], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 36, [46, 25, 87], ⟨357, false, (276359/500000)⟩⟩, ⟨.polynomial 37, [89, 88, 17], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [10, 86, 59], ⟨48, true, (317659/1000000)⟩⟩, ⟨.polynomial 39, [90, 10, 8], ⟨56, true, (76233/250000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (76233/250000)⟩, ⟨48, true, (317659/1000000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨357, false, (276359/500000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨479, true, (19969/200000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨267, true, (50439/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 46, 24], ⟨78, false, (550601/1000000)⟩⟩, ⟨.polynomial 41, [16, 89, 58], ⟨18, true, (40951/125000)⟩⟩, ⟨.polynomial 42, [13, 90, 55], ⟨78, true, (145483/500000)⟩⟩, ⟨.polynomial 43, [14, 47, 55], ⟨79, false, (425089/1000000)⟩⟩, ⟨.polynomial 43, [15, 32, 56], ⟨69, true, (60241/200000)⟩⟩, ⟨.polynomial 44, [90, 19, 77], ⟨235, true, (317659/1000000)⟩⟩, ⟨.polynomial 45, [22, 85, 72], ⟨239, true, (77347/250000)⟩⟩, ⟨.polynomial 46, [14, 87, 60], ⟨278, true, (143439/500000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (143439/500000)⟩, ⟨239, true, (77347/250000)⟩, ⟨235, true, (317659/1000000)⟩, ⟨69, true, (60241/200000)⟩, ⟨79, false, (425089/1000000)⟩, ⟨78, true, (145483/500000)⟩, ⟨18, true, (40951/125000)⟩, ⟨78, false, (550601/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [15, 87, 60], ⟨269, true, (143439/500000)⟩⟩, ⟨.polynomial 48, [81, 79, 18], ⟨357, true, (146483/500000)⟩⟩, ⟨.polynomial 49, [82, 78, 18], ⟨359, true, (320609/1000000)⟩⟩, ⟨.polynomial 50, [73, 21, 69], ⟨146, true, (1131/4000)⟩⟩, ⟨.polynomial 51, [37, 21, 70], ⟨156, true, (9577/31250)⟩⟩, ⟨.polynomial 52, [80, 12], ⟨38, true, (32209/250000)⟩⟩, ⟨.polynomial 53, [81, 17], ⟨358, true, (64129/500000)⟩⟩, ⟨.polynomial 54, [101], ⟨123, true, (279/1000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨156, true, (9577/31250)⟩, ⟨146, true, (1131/4000)⟩, ⟨359, true, (320609/1000000)⟩, ⟨357, true, (146483/500000)⟩, ⟨269, true, (143439/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [92], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 56, [90], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,2, false⟩, [68, 90, 18, 31, 113, 22], ⟨26, true, (97117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [69, 9, 110, 48, 69], ⟨37, false, (490529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 10, 111, 49, 6, 66], ⟨78, false, (238429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 11, 112, 50, 22, 95, 85], ⟨478, true, (168091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 12, 113, 51, 45, 95], ⟨157, true, (27817/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [73, 13, 114, 52, 113, 8], ⟨578, true, (30697/125000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (30697/125000)⟩, ⟨157, true, (27817/250000)⟩, ⟨478, true, (168091/1000000)⟩, ⟨78, false, (238429/500000)⟩, ⟨37, false, (490529/1000000)⟩, ⟨26, true, (97117/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [72, 29, 52, 116, 5, 106, 15], ⟨267, true, (14423/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [72, 34, 36, 116, 114, 85, 81], ⟨179, true, (30751/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 32, 114, 26, 121, 20, 110], ⟨236, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [73, 3, 24, 118, 120, 13], ⟨37, true, (122027/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [74, 4, 25, 119, 47, 115], ⟨79, true, (111489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [75, 5, 26, 120, 80, 11, 103], ⟨347, false, (556989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [76, 6, 27, 121, 80, 15], ⟨357, false, (11973/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [77, 7, 28, 122, 80, 65], ⟨378, false, (402017/1000000)⟩⟩]
def state8 : List Endpoint := [⟨378, false, (402017/1000000)⟩, ⟨357, false, (11973/25000)⟩, ⟨347, false, (556989/1000000)⟩, ⟨79, true, (111489/1000000)⟩, ⟨37, true, (122027/500000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (30751/250000)⟩, ⟨267, true, (14423/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨378, false, (402017/1000000)⟩, ⟨357, false, (11973/25000)⟩, ⟨347, false, (556989/1000000)⟩, ⟨79, true, (111489/1000000)⟩, ⟨37, true, (122027/500000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (30751/250000)⟩, ⟨267, true, (14423/125000)⟩, ⟨578, true, (30697/125000)⟩, ⟨157, true, (27817/250000)⟩, ⟨478, true, (168091/1000000)⟩, ⟨78, false, (238429/500000)⟩, ⟨37, false, (490529/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨156, true, (9577/31250)⟩, ⟨146, true, (1131/4000)⟩, ⟨359, true, (320609/1000000)⟩, ⟨357, true, (146483/500000)⟩, ⟨269, true, (143439/500000)⟩, ⟨278, true, (143439/500000)⟩, ⟨239, true, (77347/250000)⟩, ⟨69, true, (60241/200000)⟩, ⟨79, false, (425089/1000000)⟩, ⟨78, true, (145483/500000)⟩, ⟨18, true, (40951/125000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨67, true, (52483/500000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨16, true, (17701/125000)⟩, ⟨789, true, (37433/250000)⟩, ⟨137, true, (299/2000)⟩, ⟨59, true, (114027/1000000)⟩, ⟨127, true, (106481/1000000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨139, false, (66858952783/100400000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (39253043693/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (144704451410769/251000000000000)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 34, 36, 38, 43, 45, 46, 47, 49, 50, 51, 54, 58, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 89, 90, 92, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [55, 8, 26, 89, 55], ⟨578, false, (492529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 63, 87, 35, 29, 69, 68], ⟨456, true, (60479/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [55, 61, 5, 33, 30, 0, 68], ⟨457, true, (63619/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [14, 63, 89, 34, 28, 55], ⟨69, false, (617519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [15, 64, 90, 35, 32, 1, 71], ⟨456, true, (1103/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [16, 65, 91, 36, 90, 40], ⟨689, true, (3291/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [58, 0, 30, 92, 46, 85], ⟨268, true, (46509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 83, 89, 12, 88, 27, 4], ⟨567, true, (63619/500000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (63619/500000)⟩, ⟨268, true, (46509/500000)⟩, ⟨689, true, (3291/20000)⟩, ⟨456, true, (1103/8000)⟩, ⟨69, false, (617519/1000000)⟩, ⟨457, true, (63619/500000)⟩, ⟨456, true, (60479/500000)⟩, ⟨578, false, (492529/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 17, 46, 89, 90, 3, 26], ⟨467, true, (30063/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [55, 3, 30, 2, 101, 36, 96], ⟨16, true, (169787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [56, 45, 90, 32, 102, 37, 97], ⟨17, true, (29473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [56, 29, 50, 87, 30, 77, 75], ⟨569, true, (20803/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [14, 3, 84, 88, 89, 48], ⟨136, true, (70419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [57, 30, 0, 86, 91, 90], ⟨346, true, (93481/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 23, 50, 34, 107, 43, 106], ⟨27, true, (126407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [59, 24, 51, 35, 59], ⟨157, false, (434029/1000000)⟩⟩]
def state10 : List Endpoint := [⟨157, false, (434029/1000000)⟩, ⟨27, true, (126407/1000000)⟩, ⟨346, true, (93481/1000000)⟩, ⟨136, true, (70419/500000)⟩, ⟨569, true, (20803/125000)⟩, ⟨17, true, (29473/250000)⟩, ⟨16, true, (169787/1000000)⟩, ⟨467, true, (30063/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [17, 8, 88, 89, 109, 45, 1], ⟨26, true, (137521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [18, 9, 89, 90, 29, 106], ⟨67, false, (281961/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [19, 10, 90, 91, 92, 54], ⟨136, true, (40949/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [20, 11, 91, 92, 63, 3], ⟨156, false, (62037/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [20, 80, 91, 92, 32, 77], ⟨36, false, (184121/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [21, 81, 92, 93, 25, 47], ⟨67, true, (15471/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [22, 82, 93, 94, 65, 21], ⟨568, false, (183817/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [3, 86, 15, 32, 52, 115, 6], ⟨27, true, (130347/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (130347/1000000)⟩, ⟨568, false, (183817/500000)⟩, ⟨67, true, (15471/125000)⟩, ⟨36, false, (184121/500000)⟩, ⟨156, false, (62037/100000)⟩, ⟨136, true, (40949/250000)⟩, ⟨67, false, (281961/1000000)⟩, ⟨26, true, (137521/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨27, true, (130347/1000000)⟩, ⟨568, false, (183817/500000)⟩, ⟨67, true, (15471/125000)⟩, ⟨36, false, (184121/500000)⟩, ⟨156, false, (62037/100000)⟩, ⟨136, true, (40949/250000)⟩, ⟨67, false, (281961/1000000)⟩, ⟨346, true, (93481/1000000)⟩, ⟨569, true, (20803/125000)⟩, ⟨17, true, (29473/250000)⟩, ⟨16, true, (169787/1000000)⟩, ⟨467, true, (30063/250000)⟩, ⟨567, true, (63619/500000)⟩, ⟨268, true, (46509/500000)⟩, ⟨689, true, (3291/20000)⟩, ⟨456, true, (1103/8000)⟩, ⟨69, false, (617519/1000000)⟩, ⟨457, true, (63619/500000)⟩, ⟨578, false, (492529/1000000)⟩, ⟨378, false, (402017/1000000)⟩, ⟨357, false, (11973/25000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨179, true, (30751/250000)⟩, ⟨267, true, (14423/125000)⟩, ⟨478, true, (168091/1000000)⟩, ⟨78, false, (238429/500000)⟩, ⟨37, false, (490529/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (64129/500000)⟩, ⟨38, true, (32209/250000)⟩, ⟨239, true, (77347/250000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨36, true, (196509/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨789, true, (37433/250000)⟩, ⟨59, true, (114027/1000000)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨139, false, (66858952783/100400000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (144704451410769/251000000000000)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 47, 54, 56, 57, 59, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [37, 52, 22, 56, 77, 16], ⟨79, false, (71343/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [38, 53, 23, 57, 29, 22, 32], ⟨237, true, (2914/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,1, true⟩, [39, 54, 24, 58, 6, 59], ⟨157, false, (179223/500000)⟩⟩, ⟨.polynomial 57, [3, 82, 74], ⟨25, true, (316347/1000000)⟩⟩, ⟨.polynomial 58, [84, 83, 21], ⟨45, true, (156619/500000)⟩⟩, ⟨.polynomial 59, [85, 14, 63], ⟨14, true, (75973/250000)⟩⟩, ⟨.polynomial 60, [16, 82, 61], ⟨18, true, (355787/1000000)⟩⟩, ⟨.polynomial 61, [9, 83, 60], ⟨78, true, (38721/125000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (38721/125000)⟩, ⟨18, true, (355787/1000000)⟩, ⟨14, true, (75973/250000)⟩, ⟨45, true, (156619/500000)⟩, ⟨25, true, (316347/1000000)⟩, ⟨157, false, (179223/500000)⟩, ⟨237, true, (2914/15625)⟩, ⟨79, false, (71343/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [29, 80, 15], ⟨234, true, (151659/500000)⟩⟩, ⟨.polynomial 63, [7, 79, 70], ⟨239, true, (23281/62500)⟩⟩, ⟨.polynomial 64, [44, 23, 42], ⟨258, true, (210593/500000)⟩⟩, ⟨.polynomial 65, [34, 24, 64], ⟨278, true, (150701/500000)⟩⟩, ⟨.polynomial 66, [76, 75, 24], ⟨357, true, (156619/500000)⟩⟩, ⟨.polynomial 67, [77, 75, 21], ⟨359, true, (44053/125000)⟩⟩, ⟨.polynomial 68, [72, 25, 70], ⟨146, true, (76563/250000)⟩⟩, ⟨.polynomial 69, [73, 39, 69], ⟨148, true, (354091/1000000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (354091/1000000)⟩, ⟨146, true, (76563/250000)⟩, ⟨359, true, (44053/125000)⟩, ⟨357, true, (156619/500000)⟩, ⟨278, true, (150701/500000)⟩, ⟨258, true, (210593/500000)⟩, ⟨239, true, (23281/62500)⟩, ⟨234, true, (151659/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [72, 38, 68], ⟨169, true, (77251/250000)⟩⟩, ⟨.polynomial 71, [71, 39, 52], ⟨189, true, (45717/125000)⟩⟩, ⟨.polynomial 4, [101, 96, 14, 48, 69], ⟨28, true, (15017/125000)⟩⟩, ⟨.polynomial 5, [100, 11, 49, 98, 67], ⟨37, true, (258941/1000000)⟩⟩, ⟨.polynomial 6, [98, 97, 56, 13, 67], ⟨15, true, (59961/500000)⟩⟩, ⟨.polynomial 7, [100, 96, 57, 13, 69], ⟨79, true, (22787/200000)⟩⟩, ⟨.polynomial 72, [90, 27, 89, 86, 62], ⟨346, true, (24179/250000)⟩⟩, ⟨.polynomial 73, [19, 83, 18, 12, 71], ⟨245, true, (184087/1000000)⟩⟩]
def state14 : List Endpoint := [⟨245, true, (184087/1000000)⟩, ⟨346, true, (24179/250000)⟩, ⟨79, true, (22787/200000)⟩, ⟨15, true, (59961/500000)⟩, ⟨37, true, (258941/1000000)⟩, ⟨28, true, (15017/125000)⟩, ⟨189, true, (45717/125000)⟩, ⟨169, true, (77251/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [3, 11, 103, 89, 75], ⟨157, true, (116493/1000000)⟩⟩, ⟨.polynomial 13, [104, 54, 103, 12, 76], ⟨578, true, (261627/1000000)⟩⟩, ⟨.polynomial 74, [21, 83, 5, 85, 53], ⟨59, true, (65823/500000)⟩⟩, ⟨.polynomial 75, [109, 94, 21, 55, 72], ⟨13, true, (170369/1000000)⟩⟩, ⟨.polynomial 15, [0, 85, 105, 93, 66], ⟨15, true, (120713/1000000)⟩⟩, ⟨.polynomial 76, [62, 82, 105, 92, 35], ⟨368, true, (95489/1000000)⟩⟩, ⟨.polynomial 77, [10, 83, 22, 93, 49], ⟨67, true, (131561/1000000)⟩⟩, ⟨.polynomial 78, [18, 84, 94, 5, 50], ⟨567, true, (26597/200000)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (26597/200000)⟩, ⟨67, true, (131561/1000000)⟩, ⟨368, true, (95489/1000000)⟩, ⟨15, true, (120713/1000000)⟩, ⟨13, true, (170369/1000000)⟩, ⟨59, true, (65823/500000)⟩, ⟨578, true, (261627/1000000)⟩, ⟨157, true, (116493/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [37, 111, 88, 113, 95, 3, 81], ⟨137, true, (19731/125000)⟩⟩, ⟨.polynomial 22, [86, 6, 47, 112, 85, 111, 82], ⟨789, true, (159733/1000000)⟩⟩, ⟨.polynomial 79, [27, 104, 16, 34, 111, 22, 81], ⟨127, true, (3103/25000)⟩⟩, ⟨.polynomial 80, [11, 40, 50, 63, 107, 100, 76], ⟨256, true, (6077/40000)⟩⟩, ⟨.polynomial 26, [115, 6, 28, 100, 114, 99, 39], ⟨578, true, (138809/500000)⟩⟩, ⟨.polynomial 26, [116, 7, 29, 101, 115, 100, 55], ⟨36, true, (207563/1000000)⟩⟩, ⟨.polynomial 81, [93, 18, 114, 5, 31, 101, 57], ⟨16, true, (89361/500000)⟩⟩, ⟨.polynomial 27, [122, 54, 120, 111, 35, 16, 85], ⟨46, true, (1147/8000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (1147/8000)⟩, ⟨16, true, (89361/500000)⟩, ⟨36, true, (207563/1000000)⟩, ⟨578, true, (138809/500000)⟩, ⟨256, true, (6077/40000)⟩, ⟨127, true, (3103/25000)⟩, ⟨789, true, (159733/1000000)⟩, ⟨137, true, (19731/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨46, true, (1147/8000)⟩, ⟨16, true, (89361/500000)⟩, ⟨36, true, (207563/1000000)⟩, ⟨578, true, (138809/500000)⟩, ⟨256, true, (6077/40000)⟩, ⟨127, true, (3103/25000)⟩, ⟨789, true, (159733/1000000)⟩, ⟨137, true, (19731/125000)⟩, ⟨567, true, (26597/200000)⟩, ⟨67, true, (131561/1000000)⟩, ⟨368, true, (95489/1000000)⟩, ⟨15, true, (120713/1000000)⟩, ⟨59, true, (65823/500000)⟩, ⟨157, true, (116493/1000000)⟩, ⟨346, true, (24179/250000)⟩, ⟨79, true, (22787/200000)⟩, ⟨28, true, (15017/125000)⟩, ⟨169, true, (77251/250000)⟩, ⟨148, true, (354091/1000000)⟩, ⟨146, true, (76563/250000)⟩, ⟨359, true, (44053/125000)⟩, ⟨357, true, (156619/500000)⟩, ⟨239, true, (23281/62500)⟩, ⟨234, true, (151659/500000)⟩, ⟨45, true, (156619/500000)⟩, ⟨25, true, (316347/1000000)⟩, ⟨157, false, (179223/500000)⟩, ⟨79, false, (71343/200000)⟩, ⟨568, false, (183817/500000)⟩, ⟨136, true, (40949/250000)⟩, ⟨467, true, (30063/250000)⟩, ⟨456, true, (1103/8000)⟩, ⟨69, false, (617519/1000000)⟩, ⟨378, false, (402017/1000000)⟩, ⟨357, false, (11973/25000)⟩, ⟨236, true, (116837/1000000)⟩, ⟨78, false, (238429/500000)⟩, ⟨37, false, (490529/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 21, 23, 24, 25, 26, 27, 30, 31, 35, 36, 37, 39, 41, 45, 51, 55, 56, 59, 60, 61, 65, 66, 67, 68, 77, 79, 80, 81, 82, 83, 84, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [23, 55, 70, 62, 39, 30, 43], ⟨267, true, (128797/1000000)⟩⟩, ⟨.polynomial 33, [79, 53, 22, 74, 77, 11, 29], ⟨37, true, (55791/200000)⟩⟩, ⟨.polynomial 33, [80, 54, 23, 75, 78, 12, 39], ⟨568, true, (209067/1000000)⟩⟩, ⟨.polynomial 82, [66, 9, 64, 6, 23, 55, 36], ⟨569, true, (182701/1000000)⟩⟩, ⟨.polynomial 83, [52, 77, 1], ⟨56, false, (143607/250000)⟩⟩, ⟨.polynomial 41, [6, 78, 59], ⟨18, true, (182361/500000)⟩⟩, ⟨.polynomial 42, [15, 79, 58], ⟨78, true, (317561/1000000)⟩⟩, ⟨.polynomial 43, [16, 22, 58], ⟨69, true, (5289/15625)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (5289/15625)⟩, ⟨78, true, (317561/1000000)⟩, ⟨18, true, (182361/500000)⟩, ⟨56, false, (143607/250000)⟩, ⟨569, true, (182701/1000000)⟩, ⟨568, true, (209067/1000000)⟩, ⟨37, true, (55791/200000)⟩, ⟨267, true, (128797/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 84, [43, 77, 22], ⟨234, true, (306553/1000000)⟩⟩, ⟨.polynomial 47, [8, 76, 60], ⟨269, true, (314797/1000000)⟩⟩, ⟨.polynomial 85, [24, 72, 40], ⟨347, true, (19373/62500)⟩⟩, ⟨.polynomial 48, [74, 73, 19], ⟨357, true, (63797/200000)⟩⟩, ⟨.polynomial 49, [75, 73, 8], ⟨359, true, (368701/1000000)⟩⟩, ⟨.polynomial 86, [75, 23, 65], ⟨378, true, (281489/1000000)⟩⟩, ⟨.polynomial 51, [27, 22, 69], ⟨156, true, (171239/500000)⟩⟩, ⟨.polynomial 52, [1, 51], ⟨38, true, (37569/250000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (37569/250000)⟩, ⟨156, true, (171239/500000)⟩, ⟨378, true, (281489/1000000)⟩, ⟨359, true, (368701/1000000)⟩, ⟨357, true, (63797/200000)⟩, ⟨347, true, (19373/62500)⟩, ⟨269, true, (314797/1000000)⟩, ⟨234, true, (306553/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [2, 50], ⟨358, true, (149709/1000000)⟩⟩, ⟨.polynomial 54, [8], ⟨123, true, (306553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [68, 6, 94, 16, 68], ⟨37, false, (46451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,5, false⟩, [69, 7, 95, 17, 69], ⟨57, false, (55711/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 8, 96, 18, 4, 68], ⟨78, false, (89713/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 9, 97, 19, 32, 85], ⟨157, true, (117567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [17, 30, 31, 98, 96, 78, 39], ⟨179, true, (127971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [71, 26, 16, 99, 35, 95], ⟨79, true, (30333/250000)⟩⟩]
def state19 : List Endpoint := [⟨79, true, (30333/250000)⟩, ⟨179, true, (127971/1000000)⟩, ⟨157, true, (117567/1000000)⟩, ⟨78, false, (89713/200000)⟩, ⟨57, false, (55711/200000)⟩, ⟨37, false, (46451/100000)⟩, ⟨123, true, (306553/1000000)⟩, ⟨358, true, (149709/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [72, 27, 17, 100, 74, 7], ⟨357, false, (450049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 28, 18, 101, 74, 66], ⟨378, false, (401797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [74, 29, 19, 102, 74], ⟨578, false, (232967/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [59, 78, 3, 36, 51, 58, 85], ⟨457, true, (26997/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [7, 80, 101, 37, 8, 76], ⟨56, false, (142701/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [8, 81, 102, 38, 56, 76], ⟨69, false, (9172/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 82, 103, 39, 54, 2, 89], ⟨456, true, (73683/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [10, 83, 104, 40, 107, 4], ⟨567, false, (253451/1000000)⟩⟩]
def state20 : List Endpoint := [⟨567, false, (253451/1000000)⟩, ⟨456, true, (73683/500000)⟩, ⟨69, false, (9172/15625)⟩, ⟨56, false, (142701/250000)⟩, ⟨457, true, (26997/200000)⟩, ⟨578, false, (232967/500000)⟩, ⟨378, false, (401797/1000000)⟩, ⟨357, false, (450049/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [11, 84, 105, 41, 104, 38], ⟨689, true, (88501/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 0, 25, 106, 113, 104, 55], ⟨236, true, (24531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [81, 1, 26, 107, 50, 100], ⟨268, true, (97897/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [81, 13, 40, 103, 104, 4, 54], ⟨467, true, (125301/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 3, 26, 1, 115, 30, 110], ⟨16, true, (19059/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [80, 56, 66, 51, 24, 95, 93], ⟨569, true, (189331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [81, 95, 45, 27, 25, 96, 94], ⟨579, true, (122253/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [81, 24, 68, 102, 104, 98, 57], ⟨468, true, (60351/500000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (60351/500000)⟩, ⟨579, true, (122253/1000000)⟩, ⟨569, true, (189331/1000000)⟩, ⟨16, true, (19059/100000)⟩, ⟨467, true, (125301/1000000)⟩, ⟨268, true, (97897/1000000)⟩, ⟨236, true, (24531/200000)⟩, ⟨689, true, (88501/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨468, true, (60351/500000)⟩, ⟨579, true, (122253/1000000)⟩, ⟨569, true, (189331/1000000)⟩, ⟨16, true, (19059/100000)⟩, ⟨467, true, (125301/1000000)⟩, ⟨268, true, (97897/1000000)⟩, ⟨236, true, (24531/200000)⟩, ⟨567, false, (253451/1000000)⟩, ⟨456, true, (73683/500000)⟩, ⟨69, false, (9172/15625)⟩, ⟨56, false, (142701/250000)⟩, ⟨457, true, (26997/200000)⟩, ⟨578, false, (232967/500000)⟩, ⟨378, false, (401797/1000000)⟩, ⟨357, false, (450049/1000000)⟩, ⟨179, true, (127971/1000000)⟩, ⟨157, true, (117567/1000000)⟩, ⟨78, false, (89713/200000)⟩, ⟨37, false, (46451/100000)⟩, ⟨123, true, (306553/1000000)⟩, ⟨358, true, (149709/1000000)⟩, ⟨38, true, (37569/250000)⟩, ⟨378, true, (281489/1000000)⟩, ⟨357, true, (63797/200000)⟩, ⟨78, true, (317561/1000000)⟩, ⟨568, true, (209067/1000000)⟩, ⟨37, true, (55791/200000)⟩, ⟨267, true, (128797/1000000)⟩, ⟨46, true, (1147/8000)⟩, ⟨36, true, (207563/1000000)⟩, ⟨578, true, (138809/500000)⟩, ⟨256, true, (6077/40000)⟩, ⟨789, true, (159733/1000000)⟩, ⟨137, true, (19731/125000)⟩, ⟨567, true, (26597/200000)⟩, ⟨368, true, (95489/1000000)⟩, ⟨59, true, (65823/500000)⟩, ⟨346, true, (24179/250000)⟩, ⟨148, true, (354091/1000000)⟩, ⟨239, true, (23281/62500)⟩, ⟨25, true, (316347/1000000)⟩, ⟨157, false, (179223/500000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 28, 33, 37, 38, 39, 40, 42, 43, 44, 46, 47, 48, 50, 52, 54, 58, 62, 65, 66, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 16, 33, 23, 82, 40, 81], ⟨27, true, (66611/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 17, 34, 24, 69, 63, 39], ⟨478, true, (188019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 36, 67, 68, 84, 42, 1], ⟨26, true, (18433/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [17, 37, 68, 69, 21, 81], ⟨67, false, (63329/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 38, 69, 70, 71, 37], ⟨136, true, (176029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [19, 39, 70, 71, 50, 46], ⟨156, false, (588321/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [19, 61, 41, 71, 24, 58], ⟨36, false, (1771/5000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [20, 62, 42, 72, 33, 31], ⟨67, true, (138069/1000000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (138069/1000000)⟩, ⟨36, false, (1771/5000)⟩, ⟨156, false, (588321/1000000)⟩, ⟨136, true, (176029/1000000)⟩, ⟨67, false, (63329/250000)⟩, ⟨26, true, (18433/125000)⟩, ⟨478, true, (188019/1000000)⟩, ⟨27, true, (66611/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [21, 63, 43, 73, 31, 38], ⟨567, true, (138089/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [22, 64, 44, 74, 53, 21], ⟨568, false, (176641/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 68, 1, 26, 50, 91, 7], ⟨27, true, (139189/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [54, 65, 26, 69, 87, 20], ⟨79, false, (84547/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [55, 66, 27, 70, 31, 18, 51], ⟨237, true, (103917/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,1, true⟩, [56, 67, 28, 71, 7, 72], ⟨157, false, (67797/200000)⟩⟩, ⟨.polynomial 57, [3, 92, 84], ⟨25, true, (325189/1000000)⟩⟩, ⟨.polynomial 58, [94, 93, 26], ⟨45, true, (64197/200000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (64197/200000)⟩, ⟨25, true, (325189/1000000)⟩, ⟨157, false, (67797/200000)⟩, ⟨237, true, (103917/500000)⟩, ⟨79, false, (84547/250000)⟩, ⟨27, true, (139189/1000000)⟩, ⟨568, false, (176641/500000)⟩, ⟨567, true, (138089/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 87, [44, 91, 16], ⟨48, true, (357077/1000000)⟩⟩, ⟨.polynomial 60, [20, 92, 74], ⟨18, true, (37659/100000)⟩⟩, ⟨.polynomial 61, [10, 93, 73], ⟨78, true, (324069/1000000)⟩⟩, ⟨.polynomial 62, [25, 90, 56], ⟨234, true, (312371/1000000)⟩⟩, ⟨.polynomial 88, [26, 51, 86], ⟨235, true, (18379/50000)⟩⟩, ⟨.polynomial 63, [8, 90, 84], ⟨239, true, (196917/500000)⟩⟩, ⟨.polynomial 64, [53, 27, 47], ⟨258, true, (458889/1000000)⟩⟩, ⟨.polynomial 65, [50, 28, 78], ⟨278, true, (159847/500000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (159847/500000)⟩, ⟨258, true, (458889/1000000)⟩, ⟨239, true, (196917/500000)⟩, ⟨235, true, (18379/50000)⟩, ⟨234, true, (312371/1000000)⟩, ⟨78, true, (324069/1000000)⟩, ⟨18, true, (37659/100000)⟩, ⟨48, true, (357077/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 66, [90, 89, 15], ⟨357, true, (324089/1000000)⟩⟩, ⟨.polynomial 67, [91, 89, 27], ⟨359, true, (375331/1000000)⟩⟩, ⟨.polynomial 68, [86, 30, 84], ⟨146, true, (311301/1000000)⟩⟩, ⟨.polynomial 69, [87, 25, 83], ⟨148, true, (374019/1000000)⟩⟩, ⟨.polynomial 89, [44, 58, 84], ⟨158, true, (97637/200000)⟩⟩, ⟨.polynomial 70, [87, 44, 83], ⟨169, true, (313971/1000000)⟩⟩, ⟨.polynomial 71, [86, 45, 62], ⟨189, true, (11897/31250)⟩⟩, ⟨.polynomial 4, [113, 108, 16, 52, 84], ⟨28, true, (12939/100000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (12939/100000)⟩, ⟨189, true, (11897/31250)⟩, ⟨169, true, (313971/1000000)⟩, ⟨158, true, (97637/200000)⟩, ⟨148, true, (374019/1000000)⟩, ⟨146, true, (311301/1000000)⟩, ⟨359, true, (375331/1000000)⟩, ⟨357, true, (324089/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [109, 108, 68, 14, 82], ⟨15, true, (65099/500000)⟩⟩, ⟨.polynomial 7, [111, 107, 69, 14, 84], ⟨79, true, (12231/100000)⟩⟩, ⟨.polynomial 73, [19, 96, 18, 11, 85], ⟨245, true, (40511/200000)⟩⟩, ⟨.polynomial 90, [115, 97, 19, 55, 86], ⟨345, true, (64231/500000)⟩⟩, ⟨.polynomial 11, [3, 11, 114, 103, 89], ⟨157, true, (60889/500000)⟩⟩, ⟨.polynomial 74, [21, 96, 4, 98, 79], ⟨59, true, (34281/250000)⟩⟩, ⟨.polynomial 91, [100, 97, 99, 9, 80], ⟨589, true, (88317/500000)⟩⟩, ⟨.polynomial 92, [105, 94, 104, 64, 46], ⟨368, true, (55419/500000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (55419/500000)⟩, ⟨589, true, (88317/500000)⟩, ⟨59, true, (34281/250000)⟩, ⟨157, true, (60889/500000)⟩, ⟨345, true, (64231/500000)⟩, ⟨245, true, (40511/200000)⟩, ⟨79, true, (12231/100000)⟩, ⟨15, true, (65099/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨368, true, (55419/500000)⟩, ⟨589, true, (88317/500000)⟩, ⟨59, true, (34281/250000)⟩, ⟨157, true, (60889/500000)⟩, ⟨345, true, (64231/500000)⟩, ⟨245, true, (40511/200000)⟩, ⟨79, true, (12231/100000)⟩, ⟨28, true, (12939/100000)⟩, ⟨189, true, (11897/31250)⟩, ⟨169, true, (313971/1000000)⟩, ⟨148, true, (374019/1000000)⟩, ⟨146, true, (311301/1000000)⟩, ⟨359, true, (375331/1000000)⟩, ⟨357, true, (324089/1000000)⟩, ⟨278, true, (159847/500000)⟩, ⟨239, true, (196917/500000)⟩, ⟨235, true, (18379/50000)⟩, ⟨234, true, (312371/1000000)⟩, ⟨78, true, (324069/1000000)⟩, ⟨18, true, (37659/100000)⟩, ⟨48, true, (357077/1000000)⟩, ⟨45, true, (64197/200000)⟩, ⟨25, true, (325189/1000000)⟩, ⟨157, false, (67797/200000)⟩, ⟨79, false, (84547/250000)⟩, ⟨27, true, (139189/1000000)⟩, ⟨568, false, (176641/500000)⟩, ⟨36, false, (1771/5000)⟩, ⟨136, true, (176029/1000000)⟩, ⟨67, false, (63329/250000)⟩, ⟨468, true, (60351/500000)⟩, ⟨579, true, (122253/1000000)⟩, ⟨467, true, (125301/1000000)⟩, ⟨236, true, (24531/200000)⟩, ⟨567, false, (253451/1000000)⟩, ⟨456, true, (73683/500000)⟩, ⟨69, false, (9172/15625)⟩, ⟨56, false, (142701/250000)⟩, ⟨578, false, (232967/500000)⟩, ⟨378, false, (401797/1000000)⟩, ⟨357, false, (450049/1000000)⟩, ⟨78, false, (89713/200000)⟩, ⟨37, false, (46451/100000)⟩, ⟨123, true, (306553/1000000)⟩, ⟨378, true, (281489/1000000)⟩, ⟨568, true, (209067/1000000)⟩, ⟨36, true, (207563/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 35, 36, 40, 41, 44, 46, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 62, 65, 69, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 93, [82, 44, 18, 13, 38], ⟨37, true, (281597/1000000)⟩⟩, ⟨.polynomial 93, [83, 45, 19, 14, 43], ⟨578, true, (14123/50000)⟩⟩, ⟨.polynomial 77, [1, 61, 20, 71, 41], ⟨67, true, (140187/1000000)⟩⟩, ⟨.polynomial 94, [21, 61, 9, 62, 32], ⟨789, true, (163879/1000000)⟩⟩, ⟨.polynomial 95, [17, 66, 73, 7, 38], ⟨137, true, (40901/250000)⟩⟩, ⟨.polynomial 78, [18, 64, 74, 3, 44], ⟨567, true, (140391/1000000)⟩⟩, ⟨.polynomial 96, [85, 2, 84, 65, 47], ⟨689, true, (88931/500000)⟩⟩, ⟨.polynomial 22, [66, 9, 0, 89, 65, 88, 44], ⟨789, true, (20549/125000)⟩⟩]
def state27 : List Endpoint := [⟨789, true, (20549/125000)⟩, ⟨689, true, (88931/500000)⟩, ⟨567, true, (140391/1000000)⟩, ⟨137, true, (40901/250000)⟩, ⟨789, true, (163879/1000000)⟩, ⟨67, true, (140187/1000000)⟩, ⟨578, true, (14123/50000)⟩, ⟨37, true, (281597/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 79, [27, 81, 16, 33, 88, 22, 62], ⟨127, true, (26867/200000)⟩⟩, ⟨.polynomial 80, [14, 37, 44, 52, 84, 80, 59], ⟨256, true, (165857/1000000)⟩⟩, ⟨.polynomial 97, [31, 10, 76, 56, 30, 80, 65], ⟨346, true, (100501/1000000)⟩⟩, ⟨.polynomial 26, [93, 11, 29, 81, 92, 80, 38], ⟨578, true, (296409/1000000)⟩⟩, ⟨.polynomial 26, [94, 12, 30, 82, 93, 81, 50], ⟨36, true, (14083/62500)⟩⟩, ⟨.polynomial 98, [35, 43, 94, 88, 20, 48, 65], ⟨46, true, (14913/100000)⟩⟩, ⟨.polynomial 99, [33, 45, 22, 96, 94, 2, 68], ⟨157, true, (124371/1000000)⟩⟩, ⟨.polynomial 32, [32, 77, 91, 84, 58, 47, 65], ⟨267, true, (135303/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (135303/1000000)⟩, ⟨157, true, (124371/1000000)⟩, ⟨46, true, (14913/100000)⟩, ⟨36, true, (14083/62500)⟩, ⟨578, true, (296409/1000000)⟩, ⟨346, true, (100501/1000000)⟩, ⟨256, true, (165857/1000000)⟩, ⟨127, true, (26867/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 100, [102, 61, 32, 95, 38, 16, 73], ⟨268, true, (51153/500000)⟩⟩, ⟨.polynomial 33, [101, 76, 30, 96, 99, 17, 43], ⟨37, true, (59437/200000)⟩⟩, ⟨.polynomial 33, [102, 77, 31, 97, 100, 18, 60], ⟨568, true, (226023/1000000)⟩⟩, ⟨.polynomial 82, [89, 11, 87, 7, 31, 78, 58], ⟨569, true, (193531/1000000)⟩⟩, ⟨.polynomial 101, [7, 6, 9], ⟨34, true, (474959/1000000)⟩⟩, ⟨.polynomial 83, [76, 100, 2], ⟨56, false, (17421/31250)⟩⟩, ⟨.polynomial 42, [19, 101, 81], ⟨78, true, (326187/1000000)⟩⟩, ⟨.polynomial 43, [20, 29, 81], ⟨69, true, (355497/1000000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (355497/1000000)⟩, ⟨78, true, (326187/1000000)⟩, ⟨56, false, (17421/31250)⟩, ⟨34, true, (474959/1000000)⟩, ⟨569, true, (193531/1000000)⟩, ⟨568, true, (226023/1000000)⟩, ⟨37, true, (59437/200000)⟩, ⟨268, true, (51153/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨69, true, (355497/1000000)⟩, ⟨78, true, (326187/1000000)⟩, ⟨56, false, (17421/31250)⟩, ⟨34, true, (474959/1000000)⟩, ⟨569, true, (193531/1000000)⟩, ⟨568, true, (226023/1000000)⟩, ⟨37, true, (59437/200000)⟩, ⟨268, true, (51153/500000)⟩, ⟨267, true, (135303/1000000)⟩, ⟨157, true, (124371/1000000)⟩, ⟨46, true, (14913/100000)⟩, ⟨36, true, (14083/62500)⟩, ⟨578, true, (296409/1000000)⟩, ⟨346, true, (100501/1000000)⟩, ⟨256, true, (165857/1000000)⟩, ⟨127, true, (26867/200000)⟩, ⟨789, true, (20549/125000)⟩, ⟨567, true, (140391/1000000)⟩, ⟨137, true, (40901/250000)⟩, ⟨67, true, (140187/1000000)⟩, ⟨368, true, (55419/500000)⟩, ⟨589, true, (88317/500000)⟩, ⟨59, true, (34281/250000)⟩, ⟨345, true, (64231/500000)⟩, ⟨169, true, (313971/1000000)⟩, ⟨148, true, (374019/1000000)⟩, ⟨146, true, (311301/1000000)⟩, ⟨239, true, (196917/500000)⟩, ⟨18, true, (37659/100000)⟩, ⟨45, true, (64197/200000)⟩, ⟨25, true, (325189/1000000)⟩, ⟨157, false, (67797/200000)⟩, ⟨79, false, (84547/250000)⟩, ⟨27, true, (139189/1000000)⟩, ⟨136, true, (176029/1000000)⟩, ⟨467, true, (125301/1000000)⟩, ⟨236, true, (24531/200000)⟩, ⟨456, true, (73683/500000)⟩, ⟨69, false, (9172/15625)⟩, ⟨357, false, (450049/1000000)⟩, ⟨78, false, (89713/200000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 25, 26, 28, 33, 34, 35, 39, 43, 45, 46, 47, 48, 49, 52, 56, 57, 59, 60, 64, 65, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 84, [36, 69, 13], ⟨234, true, (79039/250000)⟩⟩, ⟨.polynomial 102, [15, 8, 6], ⟨258, true, (247093/500000)⟩⟩, ⟨.polynomial 46, [10, 9, 55], ⟨278, true, (330609/1000000)⟩⟩, ⟨.polynomial 47, [11, 70, 55], ⟨269, true, (321303/1000000)⟩⟩, ⟨.polynomial 85, [17, 67, 39], ⟨347, true, (159401/500000)⟩⟩, ⟨.polynomial 48, [69, 68, 22], ⟨357, true, (326391/1000000)⟩⟩, ⟨.polynomial 49, [70, 68, 10], ⟨359, true, (379531/1000000)⟩⟩, ⟨.polynomial 86, [70, 27, 60], ⟨378, true, (148419/500000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (148419/500000)⟩, ⟨359, true, (379531/1000000)⟩, ⟨357, true, (326391/1000000)⟩, ⟨347, true, (159401/500000)⟩, ⟨269, true, (321303/1000000)⟩, ⟨278, true, (330609/1000000)⟩, ⟨258, true, (247093/500000)⟩, ⟨234, true, (79039/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [17, 25, 64], ⟨156, true, (178881/500000)⟩⟩, ⟨.polynomial 52, [1, 49], ⟨38, true, (4167/25000)⟩⟩, ⟨.polynomial 53, [2, 49], ⟨358, true, (166249/1000000)⟩⟩, ⟨.polynomial 54, [10], ⟨123, true, (79039/250000)⟩⟩, ⟨.polynomial 56, [35], ⟨135, false, (435769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 7, 88, 19, 64], ⟨37, false, (28569/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 8, 89, 20, 4, 63], ⟨78, false, (219709/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [17, 32, 34, 90, 89, 72, 39], ⟨179, true, (129863/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (129863/1000000)⟩, ⟨78, false, (219709/500000)⟩, ⟨37, false, (28569/62500)⟩, ⟨135, false, (435769/500000)⟩, ⟨123, true, (79039/250000)⟩, ⟨358, true, (166249/1000000)⟩, ⟨38, true, (4167/25000)⟩, ⟨156, true, (178881/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [65, 28, 17, 91, 38, 88], ⟨79, true, (124667/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [66, 29, 18, 92, 68, 6], ⟨357, false, (109917/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 30, 19, 93, 68, 61], ⟨378, false, (16069/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [68, 31, 20, 94, 68], ⟨578, false, (114327/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [58, 72, 3, 39, 49, 57, 79], ⟨457, true, (28133/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 74, 94, 40, 53, 69], ⟨69, false, (577061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 75, 95, 41, 51, 1, 82], ⟨456, true, (151339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [8, 76, 96, 42, 98, 3], ⟨567, false, (244053/1000000)⟩⟩]
def state32 : List Endpoint := [⟨567, false, (244053/1000000)⟩, ⟨456, true, (151339/1000000)⟩, ⟨69, false, (577061/1000000)⟩, ⟨457, true, (28133/200000)⟩, ⟨578, false, (114327/250000)⟩, ⟨378, false, (16069/40000)⟩, ⟨357, false, (109917/250000)⟩, ⟨79, true, (124667/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 77, 97, 43, 96, 40], ⟨689, true, (181673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 0, 25, 98, 103, 96, 52], ⟨236, true, (124919/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [73, 35, 41, 94, 95, 3, 52], ⟨467, true, (25439/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 2, 23, 34, 104, 55, 101], ⟨16, true, (196957/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [73, 44, 95, 25, 105, 56, 102], ⟨17, true, (12309/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 87, 47, 24, 22, 88, 86], ⟨579, true, (61701/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 21, 64, 94, 96, 90, 55], ⟨468, true, (61493/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 40, 49, 25, 97, 91, 56], ⟨478, true, (198241/1000000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (198241/1000000)⟩, ⟨468, true, (61493/500000)⟩, ⟨579, true, (61701/500000)⟩, ⟨17, true, (12309/100000)⟩, ⟨16, true, (196957/1000000)⟩, ⟨467, true, (25439/200000)⟩, ⟨236, true, (124919/1000000)⟩, ⟨689, true, (181673/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [14, 49, 95, 96, 110, 62, 65], ⟨26, true, (151883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [15, 50, 96, 97, 19, 108], ⟨67, false, (244057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 51, 97, 98, 99, 52], ⟨136, true, (181403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [17, 52, 98, 99, 22, 66], ⟨156, false, (574541/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [17, 89, 56, 99, 22, 86], ⟨36, false, (87551/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [18, 90, 57, 100, 43, 38], ⟨67, true, (144311/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [19, 91, 58, 101, 32, 50], ⟨567, true, (144179/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [20, 92, 59, 102, 82, 19], ⟨568, false, (34863/100000)⟩⟩]
def state34 : List Endpoint := [⟨568, false, (34863/100000)⟩, ⟨567, true, (144179/1000000)⟩, ⟨67, true, (144311/1000000)⟩, ⟨36, false, (87551/250000)⟩, ⟨156, false, (574541/1000000)⟩, ⟨136, true, (181403/1000000)⟩, ⟨67, false, (244057/1000000)⟩, ⟨26, true, (151883/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨568, false, (34863/100000)⟩, ⟨567, true, (144179/1000000)⟩, ⟨67, true, (144311/1000000)⟩, ⟨36, false, (87551/250000)⟩, ⟨156, false, (574541/1000000)⟩, ⟨136, true, (181403/1000000)⟩, ⟨67, false, (244057/1000000)⟩, ⟨26, true, (151883/1000000)⟩, ⟨478, true, (198241/1000000)⟩, ⟨468, true, (61493/500000)⟩, ⟨579, true, (61701/500000)⟩, ⟨17, true, (12309/100000)⟩, ⟨16, true, (196957/1000000)⟩, ⟨467, true, (25439/200000)⟩, ⟨236, true, (124919/1000000)⟩, ⟨567, false, (244053/1000000)⟩, ⟨456, true, (151339/1000000)⟩, ⟨69, false, (577061/1000000)⟩, ⟨457, true, (28133/200000)⟩, ⟨578, false, (114327/250000)⟩, ⟨378, false, (16069/40000)⟩, ⟨357, false, (109917/250000)⟩, ⟨179, true, (129863/1000000)⟩, ⟨78, false, (219709/500000)⟩, ⟨37, false, (28569/62500)⟩, ⟨135, false, (435769/500000)⟩, ⟨123, true, (79039/250000)⟩, ⟨358, true, (166249/1000000)⟩, ⟨378, true, (148419/500000)⟩, ⟨359, true, (379531/1000000)⟩, ⟨357, true, (326391/1000000)⟩, ⟨278, true, (330609/1000000)⟩, ⟨258, true, (247093/500000)⟩, ⟨78, true, (326187/1000000)⟩, ⟨34, true, (474959/1000000)⟩, ⟨568, true, (226023/1000000)⟩, ⟨37, true, (59437/200000)⟩, ⟨157, true, (124371/1000000)⟩, ⟨46, true, (14913/100000)⟩, ⟨36, true, (14083/62500)⟩, ⟨578, true, (296409/1000000)⟩, ⟨346, true, (100501/1000000)⟩, ⟨256, true, (165857/1000000)⟩, ⟨789, true, (20549/125000)⟩, ⟨137, true, (40901/250000)⟩, ⟨368, true, (55419/500000)⟩, ⟨589, true, (88317/500000)⟩, ⟨59, true, (34281/250000)⟩, ⟨239, true, (196917/500000)⟩, ⟨25, true, (325189/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 37, 38, 41, 43, 45, 46, 49, 50, 51, 52, 53, 54, 56, 58, 60, 61, 62, 67, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [20, 62, 45, 72, 29, 10, 46], ⟨569, true, (195019/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 66, 2, 38, 50, 86, 8], ⟨27, true, (14333/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [53, 63, 24, 67, 84, 19], ⟨79, false, (83037/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [54, 64, 25, 68, 29, 17, 51], ⟨237, true, (43057/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,1, true⟩, [55, 65, 26, 69, 8, 70], ⟨157, false, (330617/1000000)⟩⟩, ⟨.polynomial 57, [3, 88, 82], ⟨25, true, (32933/100000)⟩⟩, ⟨.polynomial 0, [42, 89, 36], ⟨35, true, (22393/31250)⟩⟩, ⟨.polynomial 58, [91, 90, 25], ⟨45, true, (65333/200000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (65333/200000)⟩, ⟨35, true, (22393/31250)⟩, ⟨25, true, (32933/100000)⟩, ⟨157, false, (330617/1000000)⟩, ⟨237, true, (43057/200000)⟩, ⟨79, false, (83037/250000)⟩, ⟨27, true, (14333/100000)⟩, ⟨569, true, (195019/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 87, [46, 89, 17], ⟨48, true, (91279/250000)⟩⟩, ⟨.polynomial 103, [92, 11, 10], ⟨56, true, (38149/100000)⟩⟩, ⟨.polynomial 1, [93, 43, 50], ⟨58, true, (178899/250000)⟩⟩, ⟨.polynomial 60, [23, 92, 75], ⟨18, true, (382957/1000000)⟩⟩, ⟨.polynomial 61, [14, 93, 74], ⟨78, true, (330311/1000000)⟩⟩, ⟨.polynomial 62, [27, 91, 54], ⟨234, true, (15921/50000)⟩⟩, ⟨.polynomial 88, [28, 56, 87], ⟨235, true, (11993/31250)⟩⟩, ⟨.polynomial 66, [88, 87, 16], ⟨357, true, (330179/1000000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (330179/1000000)⟩, ⟨235, true, (11993/31250)⟩, ⟨234, true, (15921/50000)⟩, ⟨78, true, (330311/1000000)⟩, ⟨18, true, (382957/1000000)⟩, ⟨58, true, (178899/250000)⟩, ⟨56, true, (38149/100000)⟩, ⟨48, true, (91279/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [89, 87, 15], ⟨359, true, (381019/1000000)⟩⟩, ⟨.polynomial 104, [61, 87, 39], ⟨139, true, (386467/1000000)⟩⟩, ⟨.polynomial 68, [85, 31, 83], ⟨146, true, (62639/200000)⟩⟩, ⟨.polynomial 69, [86, 27, 82], ⟨148, true, (384241/1000000)⟩⟩, ⟨.polynomial 105, [57, 21, 85], ⟨156, true, (7231/20000)⟩⟩, ⟨.polynomial 70, [86, 43, 82], ⟨169, true, (315863/1000000)⟩⟩, ⟨.polynomial 71, [85, 44, 65], ⟨189, true, (77451/200000)⟩⟩, ⟨.polynomial 106, [109, 15, 17, 57, 83], ⟨24, true, (213119/1000000)⟩⟩]
def state37 : List Endpoint := [⟨24, true, (213119/1000000)⟩, ⟨189, true, (77451/200000)⟩, ⟨169, true, (315863/1000000)⟩, ⟨156, true, (7231/20000)⟩, ⟨148, true, (384241/1000000)⟩, ⟨146, true, (62639/200000)⟩, ⟨139, true, (386467/1000000)⟩, ⟨359, true, (381019/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [13, 106, 71, 12, 81], ⟨15, true, (849/6250)⟩⟩, ⟨.polynomial 7, [108, 105, 72, 12, 83], ⟨79, true, (1958/15625)⟩⟩, ⟨.polynomial 107, [11, 98, 22, 99, 47], ⟨236, true, (25343/200000)⟩⟩, ⟨.polynomial 73, [21, 96, 19, 59, 85], ⟨245, true, (54781/250000)⟩⟩, ⟨.polynomial 90, [21, 97, 20, 55, 86], ⟨345, true, (17249/125000)⟩⟩, ⟨.polynomial 11, [4, 13, 112, 103, 89], ⟨157, true, (15601/125000)⟩⟩, ⟨.polynomial 74, [22, 96, 5, 98, 80], ⟨59, true, (28113/200000)⟩⟩, ⟨.polynomial 108, [21, 95, 112, 10, 31], ⟨16, true, (49553/250000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (49553/250000)⟩, ⟨59, true, (28113/200000)⟩, ⟨157, true, (15601/125000)⟩, ⟨345, true, (17249/125000)⟩, ⟨245, true, (54781/250000)⟩, ⟨236, true, (25343/200000)⟩, ⟨79, true, (1958/15625)⟩, ⟨15, true, (849/6250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨16, true, (49553/250000)⟩, ⟨59, true, (28113/200000)⟩, ⟨157, true, (15601/125000)⟩, ⟨345, true, (17249/125000)⟩, ⟨245, true, (54781/250000)⟩, ⟨236, true, (25343/200000)⟩, ⟨79, true, (1958/15625)⟩, ⟨24, true, (213119/1000000)⟩, ⟨189, true, (77451/200000)⟩, ⟨169, true, (315863/1000000)⟩, ⟨148, true, (384241/1000000)⟩, ⟨146, true, (62639/200000)⟩, ⟨139, true, (386467/1000000)⟩, ⟨359, true, (381019/1000000)⟩, ⟨357, true, (330179/1000000)⟩, ⟨235, true, (11993/31250)⟩, ⟨234, true, (15921/50000)⟩, ⟨78, true, (330311/1000000)⟩, ⟨18, true, (382957/1000000)⟩, ⟨58, true, (178899/250000)⟩, ⟨48, true, (91279/250000)⟩, ⟨45, true, (65333/200000)⟩, ⟨35, true, (22393/31250)⟩, ⟨25, true, (32933/100000)⟩, ⟨157, false, (330617/1000000)⟩, ⟨237, true, (43057/200000)⟩, ⟨79, false, (83037/250000)⟩, ⟨27, true, (14333/100000)⟩, ⟨568, false, (34863/100000)⟩, ⟨36, false, (87551/250000)⟩, ⟨136, true, (181403/1000000)⟩, ⟨67, false, (244057/1000000)⟩, ⟨26, true, (151883/1000000)⟩, ⟨579, true, (61701/500000)⟩, ⟨17, true, (12309/100000)⟩, ⟨467, true, (25439/200000)⟩, ⟨567, false, (244053/1000000)⟩, ⟨456, true, (151339/1000000)⟩, ⟨69, false, (577061/1000000)⟩, ⟨578, false, (114327/250000)⟩, ⟨378, false, (16069/40000)⟩, ⟨357, false, (109917/250000)⟩, ⟨78, false, (219709/500000)⟩, ⟨37, false, (28569/62500)⟩, ⟨135, false, (435769/500000)⟩, ⟨123, true, (79039/250000)⟩, ⟨378, true, (148419/500000)⟩, ⟨278, true, (330609/1000000)⟩, ⟨568, true, (226023/1000000)⟩, ⟨36, true, (14083/62500)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 37, 38, 39, 42, 43, 45, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 63, 67, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 92, [73, 62, 72, 48, 36], ⟨368, true, (3799/31250)⟩⟩, ⟨.polynomial 93, [84, 47, 18, 15, 40], ⟨37, true, (74713/250000)⟩⟩, ⟨.polynomial 93, [85, 48, 19, 16, 45], ⟨578, true, (59797/200000)⟩⟩, ⟨.polynomial 77, [1, 65, 20, 75, 43], ⟨67, true, (36413/250000)⟩⟩, ⟨.polynomial 94, [21, 65, 10, 66, 35], ⟨789, true, (173619/1000000)⟩⟩, ⟨.polynomial 95, [19, 70, 77, 7, 41], ⟨137, true, (173379/1000000)⟩⟩, ⟨.polynomial 78, [20, 68, 78, 3, 46], ⟨567, true, (36413/250000)⟩⟩, ⟨.polynomial 109, [73, 5, 19, 90, 20, 41, 51], ⟨79, true, (126941/1000000)⟩⟩]
def state39 : List Endpoint := [⟨79, true, (126941/1000000)⟩, ⟨567, true, (36413/250000)⟩, ⟨137, true, (173379/1000000)⟩, ⟨789, true, (173619/1000000)⟩, ⟨67, true, (36413/250000)⟩, ⟨578, true, (59797/200000)⟩, ⟨37, true, (74713/250000)⟩, ⟨368, true, (3799/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 79, [26, 84, 16, 35, 90, 55, 65], ⟨127, true, (139039/1000000)⟩⟩, ⟨.polynomial 80, [13, 39, 46, 54, 87, 83, 62], ⟨256, true, (21697/125000)⟩⟩, ⟨.polynomial 97, [31, 9, 79, 59, 30, 83, 68], ⟨346, true, (26989/250000)⟩⟩, ⟨.polynomial 26, [94, 10, 28, 84, 30, 83, 40], ⟨578, true, (155017/500000)⟩⟩, ⟨.polynomial 26, [95, 11, 29, 85, 31, 84, 51], ⟨36, true, (118711/500000)⟩⟩, ⟨.polynomial 99, [31, 46, 21, 96, 95, 1, 70], ⟨157, true, (63951/500000)⟩⟩, ⟨.polynomial 110, [21, 62, 92, 33, 46, 83, 69], ⟨46, true, (31279/200000)⟩⟩, ⟨.polynomial 32, [31, 80, 94, 87, 60, 50, 68], ⟨267, true, (138001/1000000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (138001/1000000)⟩, ⟨46, true, (31279/200000)⟩, ⟨157, true, (63951/500000)⟩, ⟨36, true, (118711/500000)⟩, ⟨578, true, (155017/500000)⟩, ⟨346, true, (26989/250000)⟩, ⟨256, true, (21697/125000)⟩, ⟨127, true, (139039/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 100, [102, 64, 31, 97, 39, 15, 76], ⟨268, true, (110379/1000000)⟩⟩, ⟨.polynomial 33, [39, 79, 31, 98, 100, 16, 45], ⟨37, true, (15583/50000)⟩⟩, ⟨.polynomial 33, [40, 80, 32, 99, 101, 17, 61], ⟨568, true, (2377/10000)⟩⟩, ⟨.polynomial 82, [92, 14, 90, 7, 32, 81, 59], ⟨569, true, (50043/250000)⟩⟩, ⟨.polynomial 101, [7, 5, 9], ⟨34, true, (501773/1000000)⟩⟩, ⟨.polynomial 83, [79, 102, 2], ⟨56, false, (109159/200000)⟩⟩, ⟨.polynomial 41, [22, 103, 86], ⟨18, true, (96053/250000)⟩⟩, ⟨.polynomial 42, [19, 104, 85], ⟨78, true, (82913/250000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (82913/250000)⟩, ⟨18, true, (96053/250000)⟩, ⟨56, false, (109159/200000)⟩, ⟨34, true, (501773/1000000)⟩, ⟨569, true, (50043/250000)⟩, ⟨568, true, (2377/10000)⟩, ⟨37, true, (15583/50000)⟩, ⟨268, true, (110379/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (82913/250000)⟩, ⟨18, true, (96053/250000)⟩, ⟨56, false, (109159/200000)⟩, ⟨34, true, (501773/1000000)⟩, ⟨569, true, (50043/250000)⟩, ⟨568, true, (2377/10000)⟩, ⟨37, true, (15583/50000)⟩, ⟨268, true, (110379/1000000)⟩, ⟨267, true, (138001/1000000)⟩, ⟨46, true, (31279/200000)⟩, ⟨157, true, (63951/500000)⟩, ⟨36, true, (118711/500000)⟩, ⟨578, true, (155017/500000)⟩, ⟨346, true, (26989/250000)⟩, ⟨256, true, (21697/125000)⟩, ⟨127, true, (139039/1000000)⟩, ⟨79, true, (126941/1000000)⟩, ⟨567, true, (36413/250000)⟩, ⟨137, true, (173379/1000000)⟩, ⟨789, true, (173619/1000000)⟩, ⟨67, true, (36413/250000)⟩, ⟨368, true, (3799/31250)⟩, ⟨59, true, (28113/200000)⟩, ⟨345, true, (17249/125000)⟩, ⟨236, true, (25343/200000)⟩, ⟨169, true, (315863/1000000)⟩, ⟨148, true, (384241/1000000)⟩, ⟨146, true, (62639/200000)⟩, ⟨45, true, (65333/200000)⟩, ⟨25, true, (32933/100000)⟩, ⟨157, false, (330617/1000000)⟩, ⟨237, true, (43057/200000)⟩, ⟨79, false, (83037/250000)⟩, ⟨27, true, (14333/100000)⟩, ⟨136, true, (181403/1000000)⟩, ⟨467, true, (25439/200000)⟩, ⟨456, true, (151339/1000000)⟩, ⟨69, false, (577061/1000000)⟩, ⟨357, false, (109917/250000)⟩, ⟨78, false, (219709/500000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (94712731911/200000000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 27, 29, 33, 34, 35, 45, 47, 48, 49, 50, 51, 54, 59, 61, 62, 65, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 84, [24, 68, 13], ⟨234, true, (327671/1000000)⟩⟩, ⟨.polynomial 44, [25, 15, 64], ⟨235, true, (393291/1000000)⟩⟩, ⟨.polynomial 102, [16, 9, 7], ⟨258, true, (104331/200000)⟩⟩, ⟨.polynomial 46, [11, 10, 55], ⟨278, true, (17069/50000)⟩⟩, ⟨.polynomial 47, [12, 70, 55], ⟨269, true, (324001/1000000)⟩⟩, ⟨.polynomial 85, [18, 67, 40], ⟨347, true, (328151/1000000)⟩⟩, ⟨.polynomial 48, [69, 68, 23], ⟨357, true, (82913/250000)⟩⟩, ⟨.polynomial 49, [70, 68, 11], ⟨359, true, (96543/250000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (96543/250000)⟩, ⟨357, true, (82913/250000)⟩, ⟨347, true, (328151/1000000)⟩, ⟨269, true, (324001/1000000)⟩, ⟨278, true, (17069/50000)⟩, ⟨258, true, (104331/200000)⟩, ⟨235, true, (393291/1000000)⟩, ⟨234, true, (327671/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 86, [70, 29, 60], ⟨378, true, (19223/62500)⟩⟩, ⟨.polynomial 51, [19, 26, 64], ⟨156, true, (183277/500000)⟩⟩, ⟨.polynomial 52, [1, 49], ⟨38, true, (35091/200000)⟩⟩, ⟨.polynomial 53, [2, 49], ⟨358, true, (8769/50000)⟩⟩, ⟨.polynomial 54, [11], ⟨123, true, (327671/1000000)⟩⟩, ⟨.polynomial 56, [36], ⟨135, false, (107751/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 7, 87, 20, 64], ⟨37, false, (451843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 8, 88, 21, 4, 63], ⟨78, false, (216613/500000)⟩⟩]
def state43 : List Endpoint := [⟨78, false, (216613/500000)⟩, ⟨37, false, (451843/1000000)⟩, ⟨135, false, (107751/125000)⟩, ⟨123, true, (327671/1000000)⟩, ⟨358, true, (8769/50000)⟩, ⟨38, true, (35091/200000)⟩, ⟨156, true, (183277/500000)⟩, ⟨378, true, (19223/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [18, 33, 36, 89, 88, 72, 41], ⟨179, true, (65487/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [65, 29, 17, 90, 67, 5], ⟨357, false, (216617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [66, 30, 18, 91, 67, 60], ⟨378, false, (5021/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [67, 31, 19, 92, 67], ⟨578, false, (451843/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 71, 36, 40, 48, 56, 78], ⟨457, true, (143491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 73, 92, 41, 53, 68], ⟨69, false, (114297/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 74, 93, 42, 50, 1, 81], ⟨456, true, (153999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [7, 75, 94, 43, 96, 3], ⟨567, false, (118943/500000)⟩⟩]
def state44 : List Endpoint := [⟨567, false, (118943/500000)⟩, ⟨456, true, (153999/1000000)⟩, ⟨69, false, (114297/200000)⟩, ⟨457, true, (143491/1000000)⟩, ⟨578, false, (451843/1000000)⟩, ⟨378, false, (5021/12500)⟩, ⟨357, false, (216617/500000)⟩, ⟨179, true, (65487/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [8, 76, 95, 44, 94, 43], ⟨689, true, (149/800)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [71, 35, 40, 92, 93, 2, 52], ⟨467, true, (2003/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [70, 1, 21, 33, 101, 27, 98], ⟨16, true, (25081/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [71, 46, 93, 23, 102, 28, 99], ⟨17, true, (61949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [71, 85, 46, 22, 15, 97], ⟨127, true, (71761/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 86, 47, 23, 21, 87, 85], ⟨579, true, (62053/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 20, 64, 93, 95, 89, 56], ⟨468, true, (124421/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [17, 41, 49, 24, 96, 90, 57], ⟨478, true, (205053/1000000)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (205053/1000000)⟩, ⟨468, true, (124421/1000000)⟩, ⟨579, true, (62053/500000)⟩, ⟨127, true, (71761/500000)⟩, ⟨17, true, (61949/500000)⟩, ⟨16, true, (25081/125000)⟩, ⟨467, true, (2003/15625)⟩, ⟨689, true, (149/800)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [14, 49, 94, 95, 108, 61, 65], ⟨26, true, (30907/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [15, 50, 95, 96, 18, 106], ⟨67, false, (23789/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [16, 51, 96, 97, 32, 65], ⟨236, true, (130639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [17, 52, 97, 98, 99, 53], ⟨136, true, (37239/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [18, 53, 98, 99, 22, 66], ⟨156, false, (112579/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [18, 89, 58, 99, 22, 86], ⟨36, false, (173753/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [19, 90, 59, 100, 44, 38], ⟨67, true, (9309/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [20, 91, 60, 101, 32, 51], ⟨567, true, (18571/125000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (18571/125000)⟩, ⟨67, true, (9309/62500)⟩, ⟨36, false, (173753/500000)⟩, ⟨156, false, (112579/200000)⟩, ⟨136, true, (37239/200000)⟩, ⟨236, true, (130639/1000000)⟩, ⟨67, false, (23789/100000)⟩, ⟨26, true, (30907/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [21, 92, 61, 102, 82, 20], ⟨568, false, (345683/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 96, 1, 51, 70, 116, 8], ⟨27, true, (146027/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 97, 2, 52, 40, 29, 7], ⟨237, true, (226037/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [84, 94, 26, 98, 115, 21], ⟨79, false, (164381/500000)⟩⟩, ⟨.polynomial 57, [2, 117, 111], ⟨25, true, (332027/1000000)⟩⟩, ⟨.polynomial 0, [51, 118, 38], ⟨35, true, (92039/125000)⟩⟩, ⟨.polynomial 58, [120, 119, 25], ⟨45, true, (329491/1000000)⟩⟩, ⟨.polynomial 87, [56, 118, 16], ⟨48, true, (46727/125000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (46727/125000)⟩, ⟨45, true, (329491/1000000)⟩, ⟨35, true, (92039/125000)⟩, ⟨25, true, (332027/1000000)⟩, ⟨79, false, (164381/500000)⟩, ⟨237, true, (226037/1000000)⟩, ⟨27, true, (146027/1000000)⟩, ⟨568, false, (345683/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨48, true, (46727/125000)⟩, ⟨45, true, (329491/1000000)⟩, ⟨35, true, (92039/125000)⟩, ⟨25, true, (332027/1000000)⟩, ⟨79, false, (164381/500000)⟩, ⟨237, true, (226037/1000000)⟩, ⟨27, true, (146027/1000000)⟩, ⟨568, false, (345683/1000000)⟩, ⟨567, true, (18571/125000)⟩, ⟨67, true, (9309/62500)⟩, ⟨36, false, (173753/500000)⟩, ⟨156, false, (112579/200000)⟩, ⟨136, true, (37239/200000)⟩, ⟨236, true, (130639/1000000)⟩, ⟨67, false, (23789/100000)⟩, ⟨26, true, (30907/200000)⟩, ⟨478, true, (205053/1000000)⟩, ⟨468, true, (124421/1000000)⟩, ⟨579, true, (62053/500000)⟩, ⟨127, true, (71761/500000)⟩, ⟨17, true, (61949/500000)⟩, ⟨16, true, (25081/125000)⟩, ⟨467, true, (2003/15625)⟩, ⟨567, false, (118943/500000)⟩, ⟨456, true, (153999/1000000)⟩, ⟨69, false, (114297/200000)⟩, ⟨578, false, (451843/1000000)⟩, ⟨378, false, (5021/12500)⟩, ⟨357, false, (216617/500000)⟩, ⟨179, true, (65487/500000)⟩, ⟨78, false, (216613/500000)⟩, ⟨37, false, (451843/1000000)⟩, ⟨135, false, (107751/125000)⟩, ⟨123, true, (327671/1000000)⟩, ⟨358, true, (8769/50000)⟩, ⟨378, true, (19223/62500)⟩, ⟨359, true, (96543/250000)⟩, ⟨258, true, (104331/200000)⟩, ⟨78, true, (82913/250000)⟩, ⟨56, false, (109159/200000)⟩, ⟨34, true, (501773/1000000)⟩, ⟨568, true, (2377/10000)⟩, ⟨37, true, (15583/50000)⟩, ⟨157, true, (63951/500000)⟩, ⟨36, true, (118711/500000)⟩, ⟨578, true, (155017/500000)⟩, ⟨346, true, (26989/250000)⟩, ⟨256, true, (21697/125000)⟩, ⟨137, true, (173379/1000000)⟩, ⟨789, true, (173619/1000000)⟩, ⟨59, true, (28113/200000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 45, 48, 50, 51, 53, 54, 58, 59, 60, 61, 62, 66, 67, 70, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 103, [83, 9, 8], ⟨56, true, (24407/62500)⟩⟩, ⟨.polynomial 1, [84, 39, 46], ⟨58, true, (367343/500000)⟩⟩, ⟨.polynomial 60, [23, 83, 66], ⟨18, true, (48331/125000)⟩⟩, ⟨.polynomial 61, [12, 84, 65], ⟨78, true, (10467/31250)⟩⟩, ⟨.polynomial 62, [17, 82, 50], ⟨234, true, (66319/200000)⟩⟩, ⟨.polynomial 88, [18, 52, 78], ⟨235, true, (79443/200000)⟩⟩, ⟨.polynomial 66, [79, 78, 14], ⟨357, true, (41821/125000)⟩⟩, ⟨.polynomial 104, [55, 77, 36], ⟨139, true, (397353/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (397353/1000000)⟩, ⟨357, true, (41821/125000)⟩, ⟨235, true, (79443/200000)⟩, ⟨234, true, (66319/200000)⟩, ⟨78, true, (10467/31250)⟩, ⟨18, true, (48331/125000)⟩, ⟨58, true, (367343/500000)⟩, ⟨56, true, (24407/62500)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [75, 30, 73], ⟨146, true, (19637/62500)⟩⟩, ⟨.polynomial 69, [76, 25, 72], ⟨148, true, (391053/1000000)⟩⟩, ⟨.polynomial 105, [53, 18, 75], ⟨156, true, (36947/100000)⟩⟩, ⟨.polynomial 70, [76, 40, 72], ⟨169, true, (158487/500000)⟩⟩, ⟨.polynomial 71, [75, 41, 61], ⟨189, true, (397593/1000000)⟩⟩, ⟨.polynomial 106, [99, 14, 16, 53, 73], ⟨24, true, (112519/500000)⟩⟩, ⟨.polynomial 6, [12, 96, 64, 11, 71], ⟨15, true, (3499/25000)⟩⟩, ⟨.polynomial 107, [9, 87, 20, 88, 43], ⟨236, true, (13379/100000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (13379/100000)⟩, ⟨15, true, (3499/25000)⟩, ⟨24, true, (112519/500000)⟩, ⟨189, true, (397593/1000000)⟩, ⟨169, true, (158487/500000)⟩, ⟨156, true, (36947/100000)⟩, ⟨148, true, (391053/1000000)⟩, ⟨146, true, (19637/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 73, [19, 85, 17, 53, 74], ⟨245, true, (231329/1000000)⟩⟩, ⟨.polynomial 90, [19, 86, 18, 51, 75], ⟨345, true, (72027/500000)⟩⟩, ⟨.polynomial 74, [19, 84, 3, 86, 69], ⟨59, true, (35669/250000)⟩⟩, ⟨.polynomial 108, [18, 83, 100, 8, 26], ⟨16, true, (204459/1000000)⟩⟩, ⟨.polynomial 92, [93, 82, 92, 61, 43], ⟨368, true, (25857/200000)⟩⟩, ⟨.polynomial 93, [104, 56, 17, 14, 52], ⟨578, true, (155657/500000)⟩⟩, ⟨.polynomial 77, [64, 84, 18, 94, 49], ⟨67, true, (74853/500000)⟩⟩, ⟨.polynomial 111, [106, 72, 19, 41, 49], ⟨79, true, (31933/250000)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (31933/250000)⟩, ⟨67, true, (74853/500000)⟩, ⟨578, true, (155657/500000)⟩, ⟨368, true, (25857/200000)⟩, ⟨16, true, (204459/1000000)⟩, ⟨59, true, (35669/250000)⟩, ⟨345, true, (72027/500000)⟩, ⟨245, true, (231329/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [20, 85, 0, 86, 38], ⟨789, true, (180877/1000000)⟩⟩, ⟨.polynomial 78, [18, 87, 97, 3, 52], ⟨567, true, (149539/1000000)⟩⟩, ⟨.polynomial 96, [107, 1, 106, 88, 56], ⟨689, true, (5869/31250)⟩⟩, ⟨.polynomial 21, [39, 110, 92, 29, 99, 12, 66], ⟨137, true, (181037/1000000)⟩⟩, ⟨.polynomial 22, [90, 9, 1, 111, 89, 26, 67], ⟨789, true, (90749/500000)⟩⟩, ⟨.polynomial 109, [95, 71, 21, 112, 65, 49, 61], ⟨79, true, (65999/500000)⟩⟩, ⟨.polynomial 80, [13, 42, 54, 63, 108, 104, 83], ⟨256, true, (180349/1000000)⟩⟩, ⟨.polynomial 97, [32, 10, 100, 75, 31, 104, 89], ⟨346, true, (22691/200000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (22691/200000)⟩, ⟨256, true, (180349/1000000)⟩, ⟨79, true, (65999/500000)⟩, ⟨789, true, (90749/500000)⟩, ⟨137, true, (181037/1000000)⟩, ⟨689, true, (5869/31250)⟩, ⟨567, true, (149539/1000000)⟩, ⟨789, true, (180877/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨346, true, (22691/200000)⟩, ⟨256, true, (180349/1000000)⟩, ⟨79, true, (65999/500000)⟩, ⟨789, true, (90749/500000)⟩, ⟨137, true, (181037/1000000)⟩, ⟨567, true, (149539/1000000)⟩, ⟨67, true, (74853/500000)⟩, ⟨368, true, (25857/200000)⟩, ⟨16, true, (204459/1000000)⟩, ⟨59, true, (35669/250000)⟩, ⟨345, true, (72027/500000)⟩, ⟨236, true, (13379/100000)⟩, ⟨24, true, (112519/500000)⟩, ⟨189, true, (397593/1000000)⟩, ⟨169, true, (158487/500000)⟩, ⟨148, true, (391053/1000000)⟩, ⟨146, true, (19637/62500)⟩, ⟨357, true, (41821/125000)⟩, ⟨235, true, (79443/200000)⟩, ⟨234, true, (66319/200000)⟩, ⟨78, true, (10467/31250)⟩, ⟨18, true, (48331/125000)⟩, ⟨58, true, (367343/500000)⟩, ⟨45, true, (329491/1000000)⟩, ⟨35, true, (92039/125000)⟩, ⟨25, true, (332027/1000000)⟩, ⟨79, false, (164381/500000)⟩, ⟨237, true, (226037/1000000)⟩, ⟨27, true, (146027/1000000)⟩, ⟨568, false, (345683/1000000)⟩, ⟨36, false, (173753/500000)⟩, ⟨156, false, (112579/200000)⟩, ⟨26, true, (30907/200000)⟩, ⟨478, true, (205053/1000000)⟩, ⟨468, true, (124421/1000000)⟩, ⟨579, true, (62053/500000)⟩, ⟨127, true, (71761/500000)⟩, ⟨467, true, (2003/15625)⟩, ⟨456, true, (153999/1000000)⟩, ⟨69, false, (114297/200000)⟩, ⟨578, false, (451843/1000000)⟩, ⟨378, false, (5021/12500)⟩, ⟨357, false, (216617/500000)⟩, ⟨78, false, (216613/500000)⟩, ⟨37, false, (451843/1000000)⟩, ⟨123, true, (327671/1000000)⟩, ⟨378, true, (19223/62500)⟩, ⟨359, true, (96543/250000)⟩, ⟨568, true, (2377/10000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 42, 43, 47, 48, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 26, [80, 7, 20, 70, 22, 69, 30], ⟨578, true, (64171/200000)⟩⟩, ⟨.polynomial 26, [81, 8, 21, 71, 23, 70, 41], ⟨36, true, (49353/200000)⟩⟩, ⟨.polynomial 99, [23, 37, 15, 82, 81, 1, 56], ⟨157, true, (130977/1000000)⟩⟩, ⟨.polynomial 110, [15, 51, 78, 25, 35, 69, 55], ⟨46, true, (165309/1000000)⟩⟩, ⟨.polynomial 32, [23, 66, 80, 73, 49, 41, 54], ⟨267, true, (141443/1000000)⟩⟩, ⟨.polynomial 100, [88, 53, 23, 83, 30, 12, 62], ⟨268, true, (58171/500000)⟩⟩, ⟨.polynomial 33, [30, 65, 23, 84, 86, 13, 35], ⟨37, true, (322883/1000000)⟩⟩, ⟨.polynomial 33, [31, 66, 24, 85, 87, 14, 51], ⟨568, true, (123511/500000)⟩⟩]
def state52 : List Endpoint := [⟨568, true, (123511/500000)⟩, ⟨37, true, (322883/1000000)⟩, ⟨268, true, (58171/500000)⟩, ⟨267, true, (141443/1000000)⟩, ⟨46, true, (165309/1000000)⟩, ⟨157, true, (130977/1000000)⟩, ⟨36, true, (49353/200000)⟩, ⟨578, true, (64171/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 82, [78, 11, 76, 7, 55, 67, 49], ⟨569, true, (102859/500000)⟩⟩, ⟨.polynomial 101, [7, 5, 9], ⟨34, true, (525529/1000000)⟩⟩, ⟨.polynomial 112, [3, 53, 56], ⟨38, true, (7889/40000)⟩⟩, ⟨.polynomial 38, [7, 89, 45], ⟨48, true, (38273/100000)⟩⟩, ⟨.polynomial 83, [67, 90, 4], ⟨56, false, (536473/1000000)⟩⟩, ⟨.polynomial 41, [21, 91, 74], ⟨18, true, (390459/1000000)⟩⟩, ⟨.polynomial 42, [20, 92, 73], ⟨78, true, (167853/500000)⟩⟩, ⟨.polynomial 84, [26, 90, 15], ⟨234, true, (68049/200000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (68049/200000)⟩, ⟨78, true, (167853/500000)⟩, ⟨18, true, (390459/1000000)⟩, ⟨56, false, (536473/1000000)⟩, ⟨48, true, (38273/100000)⟩, ⟨38, true, (7889/40000)⟩, ⟨34, true, (525529/1000000)⟩, ⟨569, true, (102859/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 44, [27, 17, 86], ⟨235, true, (407139/1000000)⟩⟩, ⟨.polynomial 102, [18, 11, 9], ⟨258, true, (543713/1000000)⟩⟩, ⟨.polynomial 46, [13, 12, 77], ⟨278, true, (70157/200000)⟩⟩, ⟨.polynomial 85, [19, 88, 56], ⟨347, true, (334647/1000000)⟩⟩, ⟨.polynomial 48, [90, 89, 25], ⟨357, true, (335539/1000000)⟩⟩, ⟨.polynomial 49, [91, 89, 12], ⟨359, true, (195859/500000)⟩⟩, ⟨.polynomial 113, [64, 68, 21], ⟨358, true, (195189/1000000)⟩⟩, ⟨.polynomial 86, [92, 30, 82], ⟨378, true, (63057/200000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (63057/200000)⟩, ⟨358, true, (195189/1000000)⟩, ⟨359, true, (195859/500000)⟩, ⟨357, true, (335539/1000000)⟩, ⟨347, true, (334647/1000000)⟩, ⟨278, true, (70157/200000)⟩, ⟨258, true, (543713/1000000)⟩, ⟨235, true, (407139/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 51, [55, 29, 86], ⟨157, false, (80089/250000)⟩⟩, ⟨.polynomial 54, [9], ⟨123, true, (68049/200000)⟩⟩, ⟨.polynomial 56, [36], ⟨135, false, (427973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [84, 6, 107, 20, 84], ⟨37, false, (111989/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [85, 7, 108, 21, 17, 83], ⟨78, false, (427029/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 34, 35, 109, 108, 92, 43], ⟨179, true, (65913/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [85, 29, 15, 110, 87, 7], ⟨357, false, (213539/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [86, 30, 16, 111, 87, 80], ⟨378, false, (200823/500000)⟩⟩]
def state55 : List Endpoint := [⟨378, false, (200823/500000)⟩, ⟨357, false, (213539/500000)⟩, ⟨179, true, (65913/500000)⟩, ⟨78, false, (427029/1000000)⟩, ⟨37, false, (111989/250000)⟩, ⟨135, false, (427973/500000)⟩, ⟨123, true, (68049/200000)⟩, ⟨157, false, (80089/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨378, false, (200823/500000)⟩, ⟨357, false, (213539/500000)⟩, ⟨179, true, (65913/500000)⟩, ⟨78, false, (427029/1000000)⟩, ⟨37, false, (111989/250000)⟩, ⟨135, false, (427973/500000)⟩, ⟨123, true, (68049/200000)⟩, ⟨157, false, (80089/250000)⟩, ⟨378, true, (63057/200000)⟩, ⟨358, true, (195189/1000000)⟩, ⟨359, true, (195859/500000)⟩, ⟨357, true, (335539/1000000)⟩, ⟨347, true, (334647/1000000)⟩, ⟨278, true, (70157/200000)⟩, ⟨258, true, (543713/1000000)⟩, ⟨235, true, (407139/1000000)⟩, ⟨78, true, (167853/500000)⟩, ⟨18, true, (390459/1000000)⟩, ⟨56, false, (536473/1000000)⟩, ⟨48, true, (38273/100000)⟩, ⟨34, true, (525529/1000000)⟩, ⟨568, true, (123511/500000)⟩, ⟨37, true, (322883/1000000)⟩, ⟨46, true, (165309/1000000)⟩, ⟨157, true, (130977/1000000)⟩, ⟨36, true, (49353/200000)⟩, ⟨578, true, (64171/200000)⟩, ⟨256, true, (180349/1000000)⟩, ⟨79, true, (65999/500000)⟩, ⟨789, true, (90749/500000)⟩, ⟨137, true, (181037/1000000)⟩, ⟨567, true, (149539/1000000)⟩, ⟨67, true, (74853/500000)⟩, ⟨368, true, (25857/200000)⟩, ⟨59, true, (35669/250000)⟩, ⟨148, true, (391053/1000000)⟩, ⟨146, true, (19637/62500)⟩, ⟨45, true, (329491/1000000)⟩, ⟨25, true, (332027/1000000)⟩, ⟨79, false, (164381/500000)⟩, ⟨237, true, (226037/1000000)⟩, ⟨27, true, (146027/1000000)⟩, ⟨478, true, (205053/1000000)⟩, ⟨127, true, (71761/500000)⟩, ⟨456, true, (153999/1000000)⟩, ⟨69, false, (114297/200000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 47, 48, 55, 57, 58, 59, 60, 65, 68, 70, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 26, 16, 77, 52], ⟨578, false, (447789/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [46, 56, 29, 33, 38, 45, 63], ⟨457, true, (72787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [5, 58, 77, 34, 41, 53], ⟨69, false, (566321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 59, 78, 35, 40, 1, 66], ⟨456, true, (155953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [7, 60, 79, 36, 23, 46], ⟨468, true, (128009/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [8, 61, 80, 37, 82, 4], ⟨567, false, (232493/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 30, 49, 77, 78, 2, 42], ⟨467, true, (64489/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [55, 36, 77, 20, 86, 24, 83], ⟨17, true, (124561/1000000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (124561/1000000)⟩, ⟨467, true, (64489/500000)⟩, ⟨567, false, (232493/1000000)⟩, ⟨468, true, (128009/1000000)⟩, ⟨456, true, (155953/1000000)⟩, ⟨69, false, (566321/1000000)⟩, ⟨457, true, (72787/500000)⟩, ⟨578, false, (447789/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 69, 38, 20, 14, 81], ⟨127, true, (149659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 70, 39, 21, 19, 71, 69], ⟨579, true, (24939/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 34, 40, 21, 79, 73, 45], ⟨478, true, (209839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 42, 77, 78, 91, 49, 52], ⟨26, true, (156597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [13, 43, 78, 79, 16, 89], ⟨67, false, (58153/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [14, 44, 79, 80, 28, 53], ⟨236, true, (137879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [15, 45, 80, 81, 82, 44], ⟨136, true, (190547/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [16, 46, 81, 82, 20, 22], ⟨156, false, (552927/1000000)⟩⟩]
def state57 : List Endpoint := [⟨156, false, (552927/1000000)⟩, ⟨136, true, (190547/1000000)⟩, ⟨236, true, (137879/1000000)⟩, ⟨67, false, (58153/250000)⟩, ⟨26, true, (156597/1000000)⟩, ⟨478, true, (209839/1000000)⟩, ⟨579, true, (24939/200000)⟩, ⟨127, true, (149659/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [16, 72, 49, 82, 20, 69], ⟨36, false, (173117/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [17, 73, 50, 83, 39, 33], ⟨67, true, (76247/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [18, 74, 51, 84, 29, 44], ⟨567, true, (75993/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [19, 75, 52, 85, 65, 18], ⟨568, false, (171749/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 79, 1, 44, 58, 99, 8], ⟨27, true, (37067/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 80, 2, 45, 36, 27, 7], ⟨237, true, (29849/125000)⟩⟩, ⟨.polynomial 57, [1, 99, 93], ⟨25, true, (83567/250000)⟩⟩, ⟨.polynomial 0, [45, 100, 34], ⟨35, true, (375711/500000)⟩⟩]
def state58 : List Endpoint := [⟨35, true, (375711/500000)⟩, ⟨25, true, (83567/250000)⟩, ⟨237, true, (29849/125000)⟩, ⟨27, true, (37067/250000)⟩, ⟨568, false, (171749/500000)⟩, ⟨567, true, (75993/500000)⟩, ⟨67, true, (76247/500000)⟩, ⟨36, false, (173117/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [102, 101, 22], ⟨45, true, (165787/500000)⟩⟩, ⟨.polynomial 87, [48, 100, 20], ⟨48, true, (193159/500000)⟩⟩, ⟨.polynomial 103, [103, 8, 7], ⟨56, true, (9937/25000)⟩⟩, ⟨.polynomial 1, [104, 43, 53], ⟨58, true, (749561/1000000)⟩⟩, ⟨.polynomial 61, [10, 103, 84], ⟨78, true, (169247/500000)⟩⟩, ⟨.polynomial 88, [15, 56, 96], ⟨235, true, (102807/250000)⟩⟩, ⟨.polynomial 114, [101, 21, 54], ⟨125, true, (93409/250000)⟩⟩, ⟨.polynomial 66, [98, 97, 12], ⟨357, true, (168993/500000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (168993/500000)⟩, ⟨125, true, (93409/250000)⟩, ⟨235, true, (102807/250000)⟩, ⟨78, true, (169247/500000)⟩, ⟨58, true, (749561/1000000)⟩, ⟨56, true, (9937/25000)⟩, ⟨48, true, (193159/500000)⟩, ⟨45, true, (165787/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 104, [62, 96, 34], ⟨139, true, (405863/1000000)⟩⟩, ⟨.polynomial 68, [94, 26, 92], ⟨146, true, (157489/500000)⟩⟩, ⟨.polynomial 69, [95, 23, 91], ⟨148, true, (395839/1000000)⟩⟩, ⟨.polynomial 105, [59, 16, 94], ⟨156, true, (375963/1000000)⟩⟩, ⟨.polynomial 70, [95, 38, 91], ⟨169, true, (158913/500000)⟩⟩, ⟨.polynomial 71, [94, 39, 66], ⟨189, true, (101581/250000)⟩⟩, ⟨.polynomial 106, [118, 13, 15, 58, 92], ⟨24, true, (117801/500000)⟩⟩, ⟨.polynomial 6, [11, 115, 73, 56, 90], ⟨15, true, (14309/100000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (14309/100000)⟩, ⟨24, true, (117801/500000)⟩, ⟨189, true, (101581/250000)⟩, ⟨169, true, (158913/500000)⟩, ⟨156, true, (375963/1000000)⟩, ⟨148, true, (395839/1000000)⟩, ⟨146, true, (157489/500000)⟩, ⟨139, true, (405863/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨15, true, (14309/100000)⟩, ⟨24, true, (117801/500000)⟩, ⟨189, true, (101581/250000)⟩, ⟨169, true, (158913/500000)⟩, ⟨156, true, (375963/1000000)⟩, ⟨148, true, (395839/1000000)⟩, ⟨146, true, (157489/500000)⟩, ⟨139, true, (405863/1000000)⟩, ⟨357, true, (168993/500000)⟩, ⟨125, true, (93409/250000)⟩, ⟨235, true, (102807/250000)⟩, ⟨78, true, (169247/500000)⟩, ⟨58, true, (749561/1000000)⟩, ⟨56, true, (9937/25000)⟩, ⟨48, true, (193159/500000)⟩, ⟨45, true, (165787/500000)⟩, ⟨35, true, (375711/500000)⟩, ⟨25, true, (83567/250000)⟩, ⟨237, true, (29849/125000)⟩, ⟨568, false, (171749/500000)⟩, ⟨36, false, (173117/500000)⟩, ⟨156, false, (552927/1000000)⟩, ⟨136, true, (190547/1000000)⟩, ⟨67, false, (58153/250000)⟩, ⟨26, true, (156597/1000000)⟩, ⟨478, true, (209839/1000000)⟩, ⟨579, true, (24939/200000)⟩, ⟨127, true, (149659/1000000)⟩, ⟨17, true, (124561/1000000)⟩, ⟨467, true, (64489/500000)⟩, ⟨567, false, (232493/1000000)⟩, ⟨456, true, (155953/1000000)⟩, ⟨69, false, (566321/1000000)⟩, ⟨578, false, (447789/1000000)⟩, ⟨378, false, (200823/500000)⟩, ⟨357, false, (213539/500000)⟩, ⟨78, false, (427029/1000000)⟩, ⟨37, false, (111989/250000)⟩, ⟨135, false, (427973/500000)⟩, ⟨123, true, (68049/200000)⟩, ⟨378, true, (63057/200000)⟩, ⟨358, true, (195189/1000000)⟩, ⟨359, true, (195859/500000)⟩, ⟨258, true, (543713/1000000)⟩, ⟨18, true, (390459/1000000)⟩, ⟨56, false, (536473/1000000)⟩, ⟨568, true, (123511/500000)⟩, ⟨37, true, (322883/1000000)⟩, ⟨36, true, (49353/200000)⟩, ⟨578, true, (64171/200000)⟩, ⟨79, true, (65999/500000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 54, 57, 58, 61, 62, 65, 66, 68, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 107, [10, 71, 18, 72, 35], ⟨236, true, (141547/1000000)⟩⟩, ⟨.polynomial 73, [18, 69, 16, 44, 58], ⟨245, true, (241151/1000000)⟩⟩, ⟨.polynomial 90, [18, 70, 17, 43, 59], ⟨345, true, (4799/31250)⟩⟩, ⟨.polynomial 12, [19, 68, 3, 45, 41], ⟨59, true, (147127/1000000)⟩⟩, ⟨.polynomial 108, [17, 67, 84, 8, 23], ⟨16, true, (41881/200000)⟩⟩, ⟨.polynomial 92, [77, 66, 76, 51, 35], ⟨368, true, (34003/250000)⟩⟩, ⟨.polynomial 77, [53, 67, 17, 77, 40], ⟨67, true, (153139/1000000)⟩⟩, ⟨.polynomial 94, [18, 67, 57, 68, 30], ⟨789, true, (94053/500000)⟩⟩]
def state61 : List Endpoint := [⟨789, true, (94053/500000)⟩, ⟨67, true, (153139/1000000)⟩, ⟨368, true, (34003/250000)⟩, ⟨16, true, (41881/200000)⟩, ⟨59, true, (147127/1000000)⟩, ⟨345, true, (4799/31250)⟩, ⟨245, true, (241151/1000000)⟩, ⟨236, true, (141547/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 78, [16, 69, 79, 57, 42], ⟨567, true, (19069/125000)⟩⟩, ⟨.polynomial 115, [23, 70, 89, 34, 45], ⟨468, true, (129833/1000000)⟩⟩, ⟨.polynomial 96, [90, 2, 89, 71, 46], ⟨689, true, (48027/250000)⟩⟩, ⟨.polynomial 21, [33, 93, 75, 27, 82, 11, 56], ⟨137, true, (188099/1000000)⟩⟩, ⟨.polynomial 22, [73, 8, 1, 94, 72, 24, 57], ⟨789, true, (188747/1000000)⟩⟩, ⟨.polynomial 109, [78, 60, 20, 95, 55, 41, 51], ⟨79, true, (17023/125000)⟩⟩, ⟨.polynomial 80, [12, 36, 45, 53, 91, 87, 66], ⟨256, true, (186601/1000000)⟩⟩, ⟨.polynomial 97, [30, 9, 83, 63, 29, 87, 72], ⟨346, true, (949/8000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (949/8000)⟩, ⟨256, true, (186601/1000000)⟩, ⟨79, true, (17023/125000)⟩, ⟨789, true, (188747/1000000)⟩, ⟨137, true, (188099/1000000)⟩, ⟨689, true, (48027/250000)⟩, ⟨468, true, (129833/1000000)⟩, ⟨567, true, (19069/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 26, [98, 10, 27, 88, 28, 87, 36], ⟨578, true, (328789/1000000)⟩⟩, ⟨.polynomial 26, [99, 11, 28, 89, 29, 88, 50], ⟨36, true, (127111/500000)⟩⟩, ⟨.polynomial 99, [62, 44, 20, 100, 99, 1, 74], ⟨157, true, (133547/1000000)⟩⟩, ⟨.polynomial 110, [20, 65, 96, 31, 43, 87, 73], ⟨46, true, (86467/500000)⟩⟩, ⟨.polynomial 116, [30, 84, 29, 91, 59, 11, 58], ⟨267, true, (145917/1000000)⟩⟩, ⟨.polynomial 100, [106, 67, 31, 101, 38, 15, 80], ⟨268, true, (60857/500000)⟩⟩, ⟨.polynomial 117, [39, 83, 98, 102, 104, 0, 41], ⟨27, true, (148633/1000000)⟩⟩, ⟨.polynomial 33, [39, 84, 31, 103, 105, 17, 42], ⟨37, true, (13271/40000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (13271/40000)⟩, ⟨27, true, (148633/1000000)⟩, ⟨268, true, (60857/500000)⟩, ⟨267, true, (145917/1000000)⟩, ⟨46, true, (86467/500000)⟩, ⟨157, true, (133547/1000000)⟩, ⟨36, true, (127111/500000)⟩, ⟨578, true, (328789/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨37, true, (13271/40000)⟩, ⟨27, true, (148633/1000000)⟩, ⟨268, true, (60857/500000)⟩, ⟨267, true, (145917/1000000)⟩, ⟨46, true, (86467/500000)⟩, ⟨157, true, (133547/1000000)⟩, ⟨36, true, (127111/500000)⟩, ⟨578, true, (328789/1000000)⟩, ⟨346, true, (949/8000)⟩, ⟨256, true, (186601/1000000)⟩, ⟨79, true, (17023/125000)⟩, ⟨789, true, (188747/1000000)⟩, ⟨137, true, (188099/1000000)⟩, ⟨468, true, (129833/1000000)⟩, ⟨567, true, (19069/125000)⟩, ⟨67, true, (153139/1000000)⟩, ⟨368, true, (34003/250000)⟩, ⟨16, true, (41881/200000)⟩, ⟨59, true, (147127/1000000)⟩, ⟨345, true, (4799/31250)⟩, ⟨236, true, (141547/1000000)⟩, ⟨169, true, (158913/500000)⟩, ⟨148, true, (395839/1000000)⟩, ⟨146, true, (157489/500000)⟩, ⟨357, true, (168993/500000)⟩, ⟨45, true, (165787/500000)⟩, ⟨35, true, (375711/500000)⟩, ⟨237, true, (29849/125000)⟩, ⟨156, false, (552927/1000000)⟩, ⟨127, true, (149659/1000000)⟩, ⟨467, true, (64489/500000)⟩, ⟨456, true, (155953/1000000)⟩, ⟨69, false, (566321/1000000)⟩, ⟨378, false, (200823/500000)⟩, ⟨357, false, (213539/500000)⟩, ⟨78, false, (427029/1000000)⟩, ⟨37, false, (111989/250000)⟩, ⟨378, true, (63057/200000)⟩, ⟨359, true, (195859/500000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨125, false, (25920978237/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 27, 29, 30, 32, 39, 40, 42, 45, 51, 53, 55, 56, 58, 59, 60, 61, 64, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 33, [26, 49, 24, 68, 70, 16, 36], ⟨568, true, (254409/1000000)⟩⟩, ⟨.polynomial 82, [61, 12, 59, 8, 39, 50, 34], ⟨569, true, (42107/200000)⟩⟩, ⟨.polynomial 35, [3, 72, 66], ⟨25, true, (334633/1000000)⟩⟩, ⟨.polynomial 101, [9, 7, 11], ⟨34, true, (545781/1000000)⟩⟩, ⟨.polynomial 112, [4, 39, 41], ⟨38, true, (220031/1000000)⟩⟩, ⟨.polynomial 38, [9, 73, 18], ⟨48, true, (395767/1000000)⟩⟩, ⟨.polynomial 83, [51, 74, 5], ⟨56, false, (264543/500000)⟩⟩, ⟨.polynomial 41, [24, 75, 58], ⟨18, true, (79081/200000)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (79081/200000)⟩, ⟨56, false, (264543/500000)⟩, ⟨48, true, (395767/1000000)⟩, ⟨38, true, (220031/1000000)⟩, ⟨34, true, (545781/1000000)⟩, ⟨25, true, (334633/1000000)⟩, ⟨569, true, (42107/200000)⟩, ⟨568, true, (254409/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 42, [23, 76, 57], ⟨78, true, (339139/1000000)⟩⟩, ⟨.polynomial 43, [24, 41, 57], ⟨79, false, (160091/500000)⟩⟩, ⟨.polynomial 84, [30, 75, 18], ⟨234, true, (88293/250000)⟩⟩, ⟨.polynomial 44, [31, 20, 71], ⟨235, true, (105287/250000)⟩⟩, ⟨.polynomial 102, [21, 14, 11], ⟨258, true, (140681/250000)⟩⟩, ⟨.polynomial 46, [16, 15, 62], ⟨278, true, (360631/1000000)⟩⟩, ⟨.polynomial 85, [22, 73, 44], ⟨347, true, (340603/1000000)⟩⟩, ⟨.polynomial 48, [75, 74, 29], ⟨357, true, (42319/125000)⟩⟩]
def state65 : List Endpoint := [⟨357, true, (42319/125000)⟩, ⟨347, true, (340603/1000000)⟩, ⟨278, true, (360631/1000000)⟩, ⟨258, true, (140681/250000)⟩, ⟨235, true, (105287/250000)⟩, ⟨234, true, (88293/250000)⟩, ⟨79, false, (160091/500000)⟩, ⟨78, true, (339139/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 49, [76, 74, 14], ⟨359, true, (79307/200000)⟩⟩, ⟨.polynomial 113, [51, 54, 24], ⟨358, true, (54249/250000)⟩⟩, ⟨.polynomial 86, [77, 34, 67], ⟨378, true, (80503/250000)⟩⟩, ⟨.polynomial 51, [47, 33, 71], ⟨157, false, (2459/8000)⟩⟩, ⟨.polynomial 54, [9], ⟨123, true, (88293/250000)⟩⟩, ⟨.polynomial 56, [40], ⟨135, false, (26451/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [69, 6, 92, 22, 69], ⟨37, false, (444943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 7, 93, 23, 18, 68], ⟨78, false, (105399/250000)⟩⟩]
def state66 : List Endpoint := [⟨78, false, (105399/250000)⟩, ⟨37, false, (444943/1000000)⟩, ⟨135, false, (26451/31250)⟩, ⟨123, true, (88293/250000)⟩, ⟨157, false, (2459/8000)⟩, ⟨378, true, (80503/250000)⟩, ⟨358, true, (54249/250000)⟩, ⟨359, true, (79307/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 8, 94, 24, 18, 86, 80], ⟨478, true, (41989/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [18, 39, 40, 95, 94, 78, 46], ⟨179, true, (66259/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [71, 33, 17, 96, 73, 8], ⟨357, false, (421331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [72, 34, 18, 97, 73, 66], ⟨378, false, (200809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [73, 35, 19, 98, 73], ⟨578, false, (111089/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [61, 77, 39, 44, 54, 60, 84], ⟨457, true, (36829/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 79, 98, 45, 20, 74], ⟨69, false, (560431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 80, 99, 46, 56, 1, 87], ⟨456, true, (19701/125000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (19701/125000)⟩, ⟨69, false, (560431/1000000)⟩, ⟨457, true, (36829/250000)⟩, ⟨578, false, (111089/250000)⟩, ⟨378, false, (200809/500000)⟩, ⟨357, false, (421331/1000000)⟩, ⟨179, true, (66259/500000)⟩, ⟨478, true, (41989/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [8, 81, 100, 47, 26, 7], ⟨468, true, (66807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [9, 82, 101, 48, 103, 4], ⟨567, false, (1139/5000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [77, 39, 63, 98, 99, 2, 57], ⟨467, true, (64919/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [76, 46, 98, 21, 107, 27, 104], ⟨17, true, (62543/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [76, 90, 48, 21, 15, 102], ⟨127, true, (155461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [77, 91, 49, 22, 20, 92, 90], ⟨579, true, (62603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [16, 43, 50, 22, 100, 94, 60], ⟨478, true, (13383/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 53, 98, 99, 112, 36, 40], ⟨26, true, (31723/200000)⟩⟩]
def state68 : List Endpoint := [⟨26, true, (31723/200000)⟩, ⟨478, true, (13383/62500)⟩, ⟨579, true, (62603/500000)⟩, ⟨127, true, (155461/1000000)⟩, ⟨17, true, (62543/500000)⟩, ⟨467, true, (64919/500000)⟩, ⟨567, false, (1139/5000)⟩, ⟨468, true, (66807/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨26, true, (31723/200000)⟩, ⟨478, true, (13383/62500)⟩, ⟨579, true, (62603/500000)⟩, ⟨127, true, (155461/1000000)⟩, ⟨17, true, (62543/500000)⟩, ⟨467, true, (64919/500000)⟩, ⟨567, false, (1139/5000)⟩, ⟨468, true, (66807/500000)⟩, ⟨456, true, (19701/125000)⟩, ⟨69, false, (560431/1000000)⟩, ⟨457, true, (36829/250000)⟩, ⟨578, false, (111089/250000)⟩, ⟨378, false, (200809/500000)⟩, ⟨357, false, (421331/1000000)⟩, ⟨179, true, (66259/500000)⟩, ⟨78, false, (105399/250000)⟩, ⟨37, false, (444943/1000000)⟩, ⟨135, false, (26451/31250)⟩, ⟨123, true, (88293/250000)⟩, ⟨157, false, (2459/8000)⟩, ⟨378, true, (80503/250000)⟩, ⟨358, true, (54249/250000)⟩, ⟨359, true, (79307/200000)⟩, ⟨357, true, (42319/125000)⟩, ⟨258, true, (140681/250000)⟩, ⟨235, true, (105287/250000)⟩, ⟨78, true, (339139/1000000)⟩, ⟨18, true, (79081/200000)⟩, ⟨56, false, (264543/500000)⟩, ⟨34, true, (545781/1000000)⟩, ⟨25, true, (334633/1000000)⟩, ⟨568, true, (254409/1000000)⟩, ⟨37, true, (13271/40000)⟩, ⟨46, true, (86467/500000)⟩, ⟨157, true, (133547/1000000)⟩, ⟨36, true, (127111/500000)⟩, ⟨578, true, (328789/1000000)⟩, ⟨256, true, (186601/1000000)⟩, ⟨79, true, (17023/125000)⟩, ⟨789, true, (188747/1000000)⟩, ⟨137, true, (188099/1000000)⟩, ⟨567, true, (19069/125000)⟩, ⟨368, true, (34003/250000)⟩, ⟨59, true, (147127/1000000)⟩, ⟨237, true, (29849/125000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 33, 36, 37, 39, 40, 44, 45, 46, 47, 49, 50, 51, 52, 54, 56, 58, 67, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [13, 41, 64, 65, 16, 75], ⟨67, false, (28499/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [14, 42, 65, 66, 26, 45], ⟨236, true, (145667/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [15, 43, 66, 67, 68, 42], ⟨136, true, (12169/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [16, 44, 67, 68, 20, 22], ⟨156, false, (108123/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [16, 58, 46, 68, 20, 55], ⟨36, false, (345131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [17, 59, 47, 69, 37, 31], ⟨67, true, (155359/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [18, 60, 48, 70, 29, 42], ⟨567, true, (154531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [19, 61, 49, 71, 52, 18], ⟨568, false, (21363/62500)⟩⟩]
def state69 : List Endpoint := [⟨568, false, (21363/62500)⟩, ⟨567, true, (154531/1000000)⟩, ⟨67, true, (155359/1000000)⟩, ⟨36, false, (345131/1000000)⟩, ⟨156, false, (108123/200000)⟩, ⟨136, true, (12169/62500)⟩, ⟨236, true, (145667/1000000)⟩, ⟨67, false, (28499/125000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 65, 1, 42, 38, 85, 8], ⟨27, true, (6031/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 66, 2, 43, 34, 27, 7], ⟨237, true, (25237/100000)⟩⟩, ⟨.polynomial 57, [1, 85, 79], ⟨25, true, (13471/40000)⟩⟩, ⟨.polynomial 0, [43, 86, 34], ⟨35, true, (763327/1000000)⟩⟩, ⟨.polynomial 58, [88, 87, 22], ⟨45, true, (83329/250000)⟩⟩, ⟨.polynomial 87, [46, 86, 20], ⟨48, true, (99887/250000)⟩⟩, ⟨.polynomial 1, [89, 40, 50], ⟨58, true, (23779/31250)⟩⟩, ⟨.polynomial 61, [9, 88, 69], ⟨78, true, (341359/1000000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (341359/1000000)⟩, ⟨58, true, (23779/31250)⟩, ⟨48, true, (99887/250000)⟩, ⟨45, true, (83329/250000)⟩, ⟨35, true, (763327/1000000)⟩, ⟨25, true, (13471/40000)⟩, ⟨237, true, (25237/100000)⟩, ⟨27, true, (6031/40000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 88, [14, 53, 81], ⟨235, true, (106317/250000)⟩⟩, ⟨.polynomial 114, [86, 20, 51], ⟨125, true, (47751/125000)⟩⟩, ⟨.polynomial 66, [83, 82, 11], ⟨357, true, (340531/1000000)⟩⟩, ⟨.polynomial 104, [59, 81, 33], ⟨139, true, (413617/1000000)⟩⟩, ⟨.polynomial 69, [79, 21, 75], ⟨148, true, (6252/15625)⟩⟩, ⟨.polynomial 70, [78, 35, 74], ⟨169, true, (159259/500000)⟩⟩, ⟨.polynomial 71, [77, 36, 61], ⟨189, true, (82853/200000)⟩⟩, ⟨.polynomial 106, [101, 10, 12, 52, 75], ⟨24, true, (245071/1000000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (245071/1000000)⟩, ⟨189, true, (82853/200000)⟩, ⟨169, true, (159259/500000)⟩, ⟨148, true, (6252/15625)⟩, ⟨139, true, (413617/1000000)⟩, ⟨357, true, (340531/1000000)⟩, ⟨125, true, (47751/125000)⟩, ⟨235, true, (106317/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 6, [9, 98, 67, 51, 73], ⟨15, true, (14711/100000)⟩⟩, ⟨.polynomial 107, [8, 89, 15, 90, 38], ⟨236, true, (74787/500000)⟩⟩, ⟨.polynomial 73, [15, 87, 13, 50, 76], ⟨245, true, (249727/1000000)⟩⟩, ⟨.polynomial 90, [15, 88, 14, 48, 77], ⟨345, true, (20439/125000)⟩⟩, ⟨.polynomial 12, [16, 86, 3, 50, 45], ⟨59, true, (76393/500000)⟩⟩, ⟨.polynomial 92, [94, 83, 93, 60, 35], ⟨368, true, (14183/100000)⟩⟩, ⟨.polynomial 77, [62, 84, 14, 94, 42], ⟨67, true, (155873/1000000)⟩⟩, ⟨.polynomial 94, [15, 84, 69, 85, 30], ⟨789, true, (97397/500000)⟩⟩]
def state72 : List Endpoint := [⟨789, true, (97397/500000)⟩, ⟨67, true, (155873/1000000)⟩, ⟨368, true, (14183/100000)⟩, ⟨59, true, (76393/500000)⟩, ⟨345, true, (20439/125000)⟩, ⟨245, true, (249727/1000000)⟩, ⟨236, true, (74787/500000)⟩, ⟨15, true, (14711/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 78, [13, 86, 96, 68, 44], ⟨567, true, (154989/1000000)⟩⟩, ⟨.polynomial 115, [19, 87, 106, 34, 48], ⟨468, true, (13537/100000)⟩⟩, ⟨.polynomial 96, [107, 2, 106, 88, 49], ⟨689, true, (196059/1000000)⟩⟩, ⟨.polynomial 21, [32, 110, 92, 23, 99, 10, 63], ⟨137, true, (38851/200000)⟩⟩, ⟨.polynomial 22, [90, 7, 1, 111, 89, 21, 64], ⟨789, true, (19507/100000)⟩⟩, ⟨.polynomial 109, [95, 69, 17, 112, 59, 41, 54], ⟨79, true, (70249/500000)⟩⟩, ⟨.polynomial 80, [11, 35, 46, 56, 108, 104, 84], ⟨256, true, (24077/125000)⟩⟩, ⟨.polynomial 97, [26, 9, 100, 74, 25, 104, 89], ⟨346, true, (123303/1000000)⟩⟩]
def state73 : List Endpoint := [⟨346, true, (123303/1000000)⟩, ⟨256, true, (24077/125000)⟩, ⟨79, true, (70249/500000)⟩, ⟨789, true, (19507/100000)⟩, ⟨137, true, (38851/200000)⟩, ⟨689, true, (196059/1000000)⟩, ⟨468, true, (13537/100000)⟩, ⟨567, true, (154989/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨346, true, (123303/1000000)⟩, ⟨256, true, (24077/125000)⟩, ⟨79, true, (70249/500000)⟩, ⟨789, true, (19507/100000)⟩, ⟨137, true, (38851/200000)⟩, ⟨468, true, (13537/100000)⟩, ⟨567, true, (154989/1000000)⟩, ⟨67, true, (155873/1000000)⟩, ⟨368, true, (14183/100000)⟩, ⟨59, true, (76393/500000)⟩, ⟨345, true, (20439/125000)⟩, ⟨236, true, (74787/500000)⟩, ⟨24, true, (245071/1000000)⟩, ⟨189, true, (82853/200000)⟩, ⟨169, true, (159259/500000)⟩, ⟨148, true, (6252/15625)⟩, ⟨357, true, (340531/1000000)⟩, ⟨125, true, (47751/125000)⟩, ⟨235, true, (106317/250000)⟩, ⟨78, true, (341359/1000000)⟩, ⟨58, true, (23779/31250)⟩, ⟨45, true, (83329/250000)⟩, ⟨35, true, (763327/1000000)⟩, ⟨25, true, (13471/40000)⟩, ⟨237, true, (25237/100000)⟩, ⟨568, false, (21363/62500)⟩, ⟨36, false, (345131/1000000)⟩, ⟨156, false, (108123/200000)⟩, ⟨26, true, (31723/200000)⟩, ⟨579, true, (62603/500000)⟩, ⟨467, true, (64919/500000)⟩, ⟨456, true, (19701/125000)⟩, ⟨69, false, (560431/1000000)⟩, ⟨578, false, (111089/250000)⟩, ⟨378, false, (200809/500000)⟩, ⟨357, false, (421331/1000000)⟩, ⟨78, false, (105399/250000)⟩, ⟨37, false, (444943/1000000)⟩, ⟨135, false, (26451/31250)⟩, ⟨123, true, (88293/250000)⟩, ⟨378, true, (80503/250000)⟩, ⟨359, true, (79307/200000)⟩, ⟨18, true, (79081/200000)⟩, ⟨568, true, (254409/1000000)⟩, ⟨37, true, (13271/40000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 35, 36, 40, 42, 45, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 62, 67, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 26, [74, 8, 19, 65, 20, 64, 26], ⟨578, true, (335243/1000000)⟩⟩, ⟨.polynomial 26, [75, 9, 20, 66, 21, 65, 34], ⟨36, true, (260383/1000000)⟩⟩, ⟨.polynomial 81, [58, 46, 74, 6, 44, 66, 36], ⟨16, true, (21337/100000)⟩⟩, ⟨.polynomial 99, [45, 32, 16, 77, 76, 2, 52], ⟨157, true, (136009/1000000)⟩⟩, ⟨.polynomial 110, [16, 47, 74, 24, 32, 65, 52], ⟨46, true, (89741/500000)⟩⟩, ⟨.polynomial 116, [23, 62, 22, 69, 44, 11, 43], ⟨267, true, (76683/500000)⟩⟩, ⟨.polynomial 100, [83, 49, 24, 78, 29, 14, 58], ⟨268, true, (31653/250000)⟩⟩, ⟨.polynomial 117, [30, 61, 76, 79, 81, 0, 32], ⟨27, true, (151383/1000000)⟩⟩]
def state74 : List Endpoint := [⟨27, true, (151383/1000000)⟩, ⟨268, true, (31653/250000)⟩, ⟨267, true, (76683/500000)⟩, ⟨46, true, (89741/500000)⟩, ⟨157, true, (136009/1000000)⟩, ⟨16, true, (21337/100000)⟩, ⟨36, true, (260383/1000000)⟩, ⟨578, true, (335243/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 33, [30, 62, 24, 80, 82, 16, 33], ⟨37, true, (338929/1000000)⟩⟩, ⟨.polynomial 33, [31, 63, 25, 81, 83, 17, 46], ⟨568, true, (16273/62500)⟩⟩, ⟨.polynomial 82, [75, 13, 73, 9, 51, 64, 44], ⟨569, true, (6707/31250)⟩⟩, ⟨.polynomial 35, [3, 85, 80], ⟨25, true, (337383/1000000)⟩⟩, ⟨.polynomial 101, [10, 7, 12], ⟨34, true, (17599/31250)⟩⟩, ⟨.polynomial 118, [65, 11, 78], ⟨56, false, (65389/125000)⟩⟩, ⟨.polynomial 112, [5, 50, 54], ⟨38, true, (47869/200000)⟩⟩, ⟨.polynomial 38, [10, 87, 20], ⟨48, true, (101963/250000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (101963/250000)⟩, ⟨38, true, (47869/200000)⟩, ⟨56, false, (65389/125000)⟩, ⟨34, true, (17599/31250)⟩, ⟨25, true, (337383/1000000)⟩, ⟨569, true, (6707/31250)⟩, ⟨568, true, (16273/62500)⟩, ⟨37, true, (338929/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 41, [13, 88, 72], ⟨18, true, (39937/100000)⟩⟩, ⟨.polynomial 42, [24, 89, 71], ⟨78, true, (341873/1000000)⟩⟩, ⟨.polynomial 43, [25, 50, 71], ⟨79, false, (155779/500000)⟩⟩, ⟨.polynomial 84, [30, 89, 19], ⟨234, true, (365877/1000000)⟩⟩, ⟨.polynomial 44, [31, 21, 85], ⟨235, true, (43519/100000)⟩⟩, ⟨.polynomial 102, [22, 14, 11], ⟨258, true, (144899/250000)⟩⟩, ⟨.polynomial 46, [16, 15, 76], ⟨278, true, (186489/500000)⟩⟩, ⟨.polynomial 85, [23, 87, 53], ⟨347, true, (346141/1000000)⟩⟩]
def state76 : List Endpoint := [⟨347, true, (346141/1000000)⟩, ⟨278, true, (186489/500000)⟩, ⟨258, true, (144899/250000)⟩, ⟨235, true, (43519/100000)⟩, ⟨234, true, (365877/1000000)⟩, ⟨79, false, (155779/500000)⟩, ⟨78, true, (341873/1000000)⟩, ⟨18, true, (39937/100000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 48, [89, 88, 30], ⟨357, true, (340989/1000000)⟩⟩, ⟨.polynomial 49, [90, 88, 14], ⟨359, true, (25039/62500)⟩⟩, ⟨.polynomial 113, [61, 66, 25], ⟨358, true, (58981/250000)⟩⟩, ⟨.polynomial 86, [91, 35, 81], ⟨378, true, (32783/100000)⟩⟩, ⟨.polynomial 51, [55, 34, 85], ⟨157, false, (146313/500000)⟩⟩, ⟨.polynomial 54, [9], ⟨123, true, (365877/1000000)⟩⟩, ⟨.polynomial 56, [40], ⟨135, false, (104561/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [83, 6, 105, 22, 83], ⟨37, false, (221253/500000)⟩⟩]
def state77 : List Endpoint := [⟨37, false, (221253/500000)⟩, ⟨135, false, (104561/125000)⟩, ⟨123, true, (365877/1000000)⟩, ⟨157, false, (146313/500000)⟩, ⟨378, true, (32783/100000)⟩, ⟨358, true, (58981/250000)⟩, ⟨359, true, (25039/62500)⟩, ⟨357, true, (340989/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨37, false, (221253/500000)⟩, ⟨135, false, (104561/125000)⟩, ⟨123, true, (365877/1000000)⟩, ⟨157, false, (146313/500000)⟩, ⟨378, true, (32783/100000)⟩, ⟨358, true, (58981/250000)⟩, ⟨359, true, (25039/62500)⟩, ⟨357, true, (340989/1000000)⟩, ⟨347, true, (346141/1000000)⟩, ⟨278, true, (186489/500000)⟩, ⟨258, true, (144899/250000)⟩, ⟨235, true, (43519/100000)⟩, ⟨79, false, (155779/500000)⟩, ⟨78, true, (341873/1000000)⟩, ⟨18, true, (39937/100000)⟩, ⟨48, true, (101963/250000)⟩, ⟨38, true, (47869/200000)⟩, ⟨56, false, (65389/125000)⟩, ⟨34, true, (17599/31250)⟩, ⟨25, true, (337383/1000000)⟩, ⟨568, true, (16273/62500)⟩, ⟨37, true, (338929/1000000)⟩, ⟨27, true, (151383/1000000)⟩, ⟨46, true, (89741/500000)⟩, ⟨157, true, (136009/1000000)⟩, ⟨36, true, (260383/1000000)⟩, ⟨578, true, (335243/1000000)⟩, ⟨346, true, (123303/1000000)⟩, ⟨256, true, (24077/125000)⟩, ⟨79, true, (70249/500000)⟩, ⟨789, true, (19507/100000)⟩, ⟨137, true, (38851/200000)⟩, ⟨567, true, (154989/1000000)⟩, ⟨67, true, (155873/1000000)⟩, ⟨368, true, (14183/100000)⟩, ⟨59, true, (76393/500000)⟩, ⟨169, true, (159259/500000)⟩, ⟨148, true, (6252/15625)⟩, ⟨45, true, (83329/250000)⟩, ⟨237, true, (25237/100000)⟩, ⟨456, true, (19701/125000)⟩, ⟨69, false, (560431/1000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 46, 47, 53, 56, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 7, 71, 21, 16, 47], ⟨78, false, (41711/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 8, 72, 22, 16, 65, 59], ⟨478, true, (215489/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [19, 34, 35, 73, 72, 57, 38], ⟨179, true, (133093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [50, 29, 16, 74, 52, 8], ⟨357, false, (416589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [51, 30, 17, 75, 52, 46], ⟨378, false, (80319/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [52, 31, 18, 76, 52], ⟨578, false, (220811/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 56, 35, 39, 44, 46, 63], ⟨457, true, (5963/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 58, 76, 40, 19, 53], ⟨69, false, (555109/1000000)⟩⟩]
def state78 : List Endpoint := [⟨69, false, (555109/1000000)⟩, ⟨457, true, (5963/40000)⟩, ⟨578, false, (220811/500000)⟩, ⟨378, false, (80319/200000)⟩, ⟨357, false, (416589/1000000)⟩, ⟨179, true, (133093/1000000)⟩, ⟨478, true, (215489/1000000)⟩, ⟨78, false, (41711/100000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 59, 77, 41, 46, 1, 66], ⟨456, true, (39771/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [8, 60, 78, 42, 24, 7], ⟨468, true, (138981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [9, 61, 79, 43, 81, 4], ⟨567, false, (55989/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [55, 41, 76, 20, 84, 25, 81], ⟨17, true, (125507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 68, 43, 20, 14, 80], ⟨127, true, (16067/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 69, 44, 21, 19, 70, 68], ⟨579, true, (3141/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 38, 45, 21, 78, 72, 51], ⟨478, true, (109099/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [11, 47, 76, 77, 89, 34, 37], ⟨26, true, (160589/1000000)⟩⟩]
def state79 : List Endpoint := [⟨26, true, (160589/1000000)⟩, ⟨478, true, (109099/500000)⟩, ⟨579, true, (3141/25000)⟩, ⟨127, true, (16067/100000)⟩, ⟨17, true, (125507/1000000)⟩, ⟨567, false, (55989/250000)⟩, ⟨468, true, (138981/1000000)⟩, ⟨456, true, (39771/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [12, 48, 77, 78, 16, 87], ⟨67, false, (112087/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [13, 49, 78, 79, 28, 56], ⟨236, true, (38373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [14, 50, 79, 80, 19, 21], ⟨156, false, (528337/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [14, 70, 53, 80, 19, 67], ⟨36, false, (86039/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [15, 71, 54, 81, 41, 33], ⟨67, true, (157657/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [16, 72, 55, 82, 29, 6], ⟨467, true, (130687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [17, 73, 56, 83, 29, 48], ⟨567, true, (156599/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [18, 74, 57, 84, 65, 17], ⟨568, false, (13633/40000)⟩⟩]
def state80 : List Endpoint := [⟨568, false, (13633/40000)⟩, ⟨567, true, (156599/1000000)⟩, ⟨467, true, (130687/1000000)⟩, ⟨67, true, (157657/1000000)⟩, ⟨36, false, (86039/250000)⟩, ⟨156, false, (528337/1000000)⟩, ⟨236, true, (38373/250000)⟩, ⟨67, false, (112087/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 78, 1, 48, 43, 97, 8], ⟨27, true, (19177/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [6, 79, 2, 49, 36, 27, 7], ⟨237, true, (66507/250000)⟩⟩, ⟨.polynomial 57, [1, 97, 92], ⟨25, true, (42427/125000)⟩⟩, ⟨.polynomial 0, [48, 98, 34], ⟨35, true, (386459/500000)⟩⟩, ⟨.polynomial 58, [100, 99, 21], ⟨45, true, (13403/40000)⟩⟩, ⟨.polynomial 87, [52, 98, 19], ⟨48, true, (411463/1000000)⟩⟩, ⟨.polynomial 1, [101, 43, 56], ⟨58, true, (192529/250000)⟩⟩, ⟨.polynomial 61, [10, 100, 82], ⟨78, true, (343657/1000000)⟩⟩]
def state81 : List Endpoint := [⟨78, true, (343657/1000000)⟩, ⟨58, true, (192529/250000)⟩, ⟨48, true, (411463/1000000)⟩, ⟨45, true, (13403/40000)⟩, ⟨35, true, (386459/500000)⟩, ⟨25, true, (42427/125000)⟩, ⟨237, true, (66507/250000)⟩, ⟨27, true, (19177/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 88, [14, 60, 94], ⟨235, true, (109777/250000)⟩⟩, ⟨.polynomial 114, [99, 20, 57], ⟨125, true, (389679/1000000)⟩⟩, ⟨.polynomial 119, [61, 95, 12], ⟨347, true, (34699/100000)⟩⟩, ⟨.polynomial 66, [97, 96, 12], ⟨357, true, (342599/1000000)⟩⟩, ⟨.polynomial 104, [67, 95, 33], ⟨139, true, (105087/250000)⟩⟩, ⟨.polynomial 69, [93, 22, 89], ⟨148, true, (202099/500000)⟩⟩, ⟨.polynomial 105, [62, 15, 92], ⟨156, true, (48201/125000)⟩⟩, ⟨.polynomial 70, [93, 36, 89], ⟨169, true, (319093/1000000)⟩⟩]
def state82 : List Endpoint := [⟨169, true, (319093/1000000)⟩, ⟨156, true, (48201/125000)⟩, ⟨148, true, (202099/500000)⟩, ⟨139, true, (105087/250000)⟩, ⟨357, true, (342599/1000000)⟩, ⟨347, true, (34699/100000)⟩, ⟨125, true, (389679/1000000)⟩, ⟨235, true, (109777/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨169, true, (319093/1000000)⟩, ⟨156, true, (48201/125000)⟩, ⟨148, true, (202099/500000)⟩, ⟨139, true, (105087/250000)⟩, ⟨357, true, (342599/1000000)⟩, ⟨347, true, (34699/100000)⟩, ⟨125, true, (389679/1000000)⟩, ⟨235, true, (109777/250000)⟩, ⟨78, true, (343657/1000000)⟩, ⟨58, true, (192529/250000)⟩, ⟨48, true, (411463/1000000)⟩, ⟨45, true, (13403/40000)⟩, ⟨35, true, (386459/500000)⟩, ⟨25, true, (42427/125000)⟩, ⟨237, true, (66507/250000)⟩, ⟨568, false, (13633/40000)⟩, ⟨36, false, (86039/250000)⟩, ⟨156, false, (528337/1000000)⟩, ⟨67, false, (112087/500000)⟩, ⟨26, true, (160589/1000000)⟩, ⟨478, true, (109099/500000)⟩, ⟨579, true, (3141/25000)⟩, ⟨17, true, (125507/1000000)⟩, ⟨567, false, (55989/250000)⟩, ⟨456, true, (39771/250000)⟩, ⟨69, false, (555109/1000000)⟩, ⟨578, false, (220811/500000)⟩, ⟨378, false, (80319/200000)⟩, ⟨357, false, (416589/1000000)⟩, ⟨179, true, (133093/1000000)⟩, ⟨78, false, (41711/100000)⟩, ⟨37, false, (221253/500000)⟩, ⟨135, false, (104561/125000)⟩, ⟨123, true, (365877/1000000)⟩, ⟨378, true, (32783/100000)⟩, ⟨358, true, (58981/250000)⟩, ⟨359, true, (25039/62500)⟩, ⟨258, true, (144899/250000)⟩, ⟨18, true, (39937/100000)⟩, ⟨56, false, (65389/125000)⟩, ⟨34, true, (17599/31250)⟩, ⟨568, true, (16273/62500)⟩, ⟨37, true, (338929/1000000)⟩, ⟨36, true, (260383/1000000)⟩, ⟨578, true, (335243/1000000)⟩, ⟨79, true, (70249/500000)⟩, ⟨789, true, (19507/100000)⟩, ⟨59, true, (76393/500000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 46, 50, 54, 57, 58, 60, 61, 65, 66, 69, 70, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 71, [58, 29, 46], ⟨189, true, (421163/1000000)⟩⟩, ⟨.polynomial 106, [81, 12, 14, 41, 56], ⟨24, true, (50727/200000)⟩⟩, ⟨.polynomial 6, [11, 78, 49, 40, 54], ⟨15, true, (4729/31250)⟩⟩, ⟨.polynomial 107, [10, 70, 17, 71, 31], ⟨236, true, (31483/200000)⟩⟩, ⟨.polynomial 73, [17, 68, 15, 41, 57], ⟨245, true, (257587/1000000)⟩⟩, ⟨.polynomial 90, [17, 69, 16, 40, 58], ⟨345, true, (172201/1000000)⟩⟩, ⟨.polynomial 12, [18, 67, 3, 42, 38], ⟨59, true, (19801/125000)⟩⟩, ⟨.polynomial 120, [75, 67, 74, 8, 30], ⟨136, true, (99373/500000)⟩⟩]
def state83 : List Endpoint := [⟨136, true, (99373/500000)⟩, ⟨59, true, (19801/125000)⟩, ⟨345, true, (172201/1000000)⟩, ⟨245, true, (257587/1000000)⟩, ⟨236, true, (31483/200000)⟩, ⟨15, true, (4729/31250)⟩, ⟨24, true, (50727/200000)⟩, ⟨189, true, (421163/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 92, [76, 65, 75, 49, 31], ⟨368, true, (146739/1000000)⟩⟩, ⟨.polynomial 77, [51, 66, 17, 76, 36], ⟨67, true, (15807/100000)⟩⟩, ⟨.polynomial 94, [18, 66, 55, 67, 28], ⟨789, true, (100427/500000)⟩⟩, ⟨.polynomial 121, [16, 68, 78, 31, 38], ⟨467, true, (32721/250000)⟩⟩, ⟨.polynomial 78, [16, 69, 79, 56, 39], ⟨567, true, (39243/250000)⟩⟩, ⟨.polynomial 115, [23, 70, 88, 33, 43], ⟨468, true, (14039/100000)⟩⟩, ⟨.polynomial 21, [6, 91, 74, 26, 81, 11, 53], ⟨137, true, (199647/1000000)⟩⟩, ⟨.polynomial 109, [76, 57, 18, 92, 51, 37, 47], ⟨79, true, (5781/40000)⟩⟩]
def state84 : List Endpoint := [⟨79, true, (5781/40000)⟩, ⟨137, true, (199647/1000000)⟩, ⟨468, true, (14039/100000)⟩, ⟨567, true, (39243/250000)⟩, ⟨467, true, (32721/250000)⟩, ⟨789, true, (100427/500000)⟩, ⟨67, true, (15807/100000)⟩, ⟨368, true, (146739/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 80, [11, 8, 40, 49, 89, 85, 65], ⟨256, true, (198451/1000000)⟩⟩, ⟨.polynomial 97, [28, 8, 81, 60, 27, 85, 70], ⟨346, true, (63691/500000)⟩⟩, ⟨.polynomial 26, [95, 9, 26, 86, 27, 85, 34], ⟨578, true, (340623/1000000)⟩⟩, ⟨.polynomial 26, [96, 10, 27, 87, 28, 86, 45], ⟨36, true, (265447/1000000)⟩⟩, ⟨.polynomial 81, [79, 62, 95, 5, 58, 87, 47], ⟨16, true, (108603/500000)⟩⟩, ⟨.polynomial 99, [59, 42, 20, 98, 97, 2, 73], ⟨157, true, (34519/250000)⟩⟩, ⟨.polynomial 110, [20, 63, 95, 31, 41, 86, 73], ⟨46, true, (185221/1000000)⟩⟩, ⟨.polynomial 116, [30, 83, 29, 90, 56, 10, 55], ⟨267, true, (80401/500000)⟩⟩]
def state85 : List Endpoint := [⟨267, true, (80401/500000)⟩, ⟨46, true, (185221/1000000)⟩, ⟨157, true, (34519/250000)⟩, ⟨16, true, (108603/500000)⟩, ⟨36, true, (265447/1000000)⟩, ⟨578, true, (340623/1000000)⟩, ⟨346, true, (63691/500000)⟩, ⟨256, true, (198451/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨267, true, (80401/500000)⟩, ⟨46, true, (185221/1000000)⟩, ⟨157, true, (34519/250000)⟩, ⟨16, true, (108603/500000)⟩, ⟨36, true, (265447/1000000)⟩, ⟨578, true, (340623/1000000)⟩, ⟨346, true, (63691/500000)⟩, ⟨256, true, (198451/1000000)⟩, ⟨79, true, (5781/40000)⟩, ⟨137, true, (199647/1000000)⟩, ⟨468, true, (14039/100000)⟩, ⟨567, true, (39243/250000)⟩, ⟨467, true, (32721/250000)⟩, ⟨789, true, (100427/500000)⟩, ⟨67, true, (15807/100000)⟩, ⟨368, true, (146739/1000000)⟩, ⟨59, true, (19801/125000)⟩, ⟨345, true, (172201/1000000)⟩, ⟨236, true, (31483/200000)⟩, ⟨169, true, (319093/1000000)⟩, ⟨148, true, (202099/500000)⟩, ⟨357, true, (342599/1000000)⟩, ⟨235, true, (109777/250000)⟩, ⟨45, true, (13403/40000)⟩, ⟨35, true, (386459/500000)⟩, ⟨25, true, (42427/125000)⟩, ⟨237, true, (66507/250000)⟩, ⟨568, false, (13633/40000)⟩, ⟨156, false, (528337/1000000)⟩, ⟨456, true, (39771/250000)⟩, ⟨69, false, (555109/1000000)⟩, ⟨378, false, (80319/200000)⟩, ⟨357, false, (416589/1000000)⟩, ⟨78, false, (41711/100000)⟩, ⟨37, false, (221253/500000)⟩, ⟨378, true, (32783/100000)⟩, ⟨359, true, (25039/62500)⟩, ⟨568, true, (16273/62500)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 24, 26, 28, 31, 35, 36, 37, 38, 39, 41, 48, 49, 51, 52, 54, 55, 58, 60, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 100, [69, 37, 22, 64, 25, 15, 45], ⟨268, true, (131041/1000000)⟩⟩, ⟨.polynomial 117, [26, 48, 62, 65, 67, 0, 28], ⟨27, true, (38437/250000)⟩⟩, ⟨.polynomial 33, [26, 49, 23, 66, 68, 17, 29], ⟨37, true, (86107/250000)⟩⟩, ⟨.polynomial 33, [27, 50, 24, 67, 69, 18, 37], ⟨568, true, (66321/250000)⟩⟩, ⟨.polynomial 82, [61, 17, 59, 9, 40, 51, 35], ⟨569, true, (27271/125000)⟩⟩, ⟨.polynomial 35, [3, 71, 66], ⟨25, true, (84937/250000)⟩⟩, ⟨.polynomial 101, [10, 7, 12], ⟨34, true, (11561/20000)⟩⟩, ⟨.polynomial 118, [52, 11, 64], ⟨56, false, (16189/31250)⟩⟩]
def state86 : List Endpoint := [⟨56, false, (16189/31250)⟩, ⟨34, true, (11561/20000)⟩, ⟨25, true, (84937/250000)⟩, ⟨569, true, (27271/125000)⟩, ⟨568, true, (66321/250000)⟩, ⟨37, true, (86107/250000)⟩, ⟨27, true, (38437/250000)⟩, ⟨268, true, (131041/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 112, [5, 41, 43], ⟨38, true, (63787/250000)⟩⟩, ⟨.polynomial 38, [10, 73, 19], ⟨48, true, (418611/1000000)⟩⟩, ⟨.polynomial 41, [13, 74, 58], ⟨18, true, (201603/500000)⟩⟩, ⟨.polynomial 42, [25, 75, 58], ⟨78, true, (34407/100000)⟩⟩, ⟨.polynomial 43, [26, 42, 58], ⟨79, false, (304039/1000000)⟩⟩, ⟨.polynomial 84, [31, 75, 19], ⟨234, true, (377797/1000000)⟩⟩, ⟨.polynomial 44, [32, 21, 71], ⟨235, true, (224433/500000)⟩⟩, ⟨.polynomial 102, [22, 14, 11], ⟨258, true, (74347/125000)⟩⟩]
def state87 : List Endpoint := [⟨258, true, (74347/125000)⟩, ⟨235, true, (224433/500000)⟩, ⟨234, true, (377797/1000000)⟩, ⟨79, false, (304039/1000000)⟩, ⟨78, true, (34407/100000)⟩, ⟨18, true, (201603/500000)⟩, ⟨48, true, (418611/1000000)⟩, ⟨38, true, (63787/250000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 46, [16, 15, 63], ⟨278, true, (384843/1000000)⟩⟩, ⟨.polynomial 85, [23, 73, 29], ⟨347, true, (175633/500000)⟩⟩, ⟨.polynomial 48, [75, 74, 29], ⟨357, true, (85743/250000)⟩⟩, ⟨.polynomial 49, [76, 74, 14], ⟨359, true, (50521/125000)⟩⟩, ⟨.polynomial 113, [52, 55, 25], ⟨358, true, (31483/125000)⟩⟩, ⟨.polynomial 86, [77, 36, 68], ⟨378, true, (332739/1000000)⟩⟩, ⟨.polynomial 51, [50, 33, 71], ⟨157, false, (55673/200000)⟩⟩, ⟨.polynomial 54, [9], ⟨123, true, (377797/1000000)⟩⟩]
def state88 : List Endpoint := [⟨123, true, (377797/1000000)⟩, ⟨157, false, (55673/200000)⟩, ⟨378, true, (332739/1000000)⟩, ⟨358, true, (31483/125000)⟩, ⟨359, true, (50521/125000)⟩, ⟨357, true, (85743/250000)⟩, ⟨347, true, (175633/500000)⟩, ⟨278, true, (384843/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 56, [41], ⟨135, false, (827799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 6, 91, 22, 70], ⟨37, false, (440523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [71, 7, 92, 23, 17, 69], ⟨78, false, (8269/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 8, 93, 24, 71, 65], ⟨378, false, (200787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 9, 94, 25, 18, 87, 81], ⟨478, true, (220411/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [21, 40, 43, 95, 94, 79, 48], ⟨179, true, (33397/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [73, 35, 18, 96, 75, 9], ⟨357, false, (412701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [74, 36, 19, 97, 74], ⟨578, false, (17577/40000)⟩⟩]
def state89 : List Endpoint := [⟨578, false, (17577/40000)⟩, ⟨357, false, (412701/1000000)⟩, ⟨179, true, (33397/250000)⟩, ⟨478, true, (220411/1000000)⟩, ⟨378, false, (200787/500000)⟩, ⟨78, false, (8269/20000)⟩, ⟨37, false, (440523/1000000)⟩, ⟨135, false, (827799/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 78, 40, 46, 55, 61, 84], ⟨457, true, (150761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [6, 80, 97, 47, 20, 75], ⟨69, false, (550573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 81, 98, 48, 57, 1, 87], ⟨456, true, (40111/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [8, 82, 99, 49, 25, 6], ⟨468, true, (143739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,7, true⟩, [9, 83, 100, 50, 102, 4], ⟨567, false, (220821/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [77, 50, 97, 20, 105, 26, 102], ⟨17, true, (62957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [77, 89, 47, 20, 14, 101], ⟨127, true, (165317/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [14, 41, 48, 20, 98, 92, 59], ⟨478, true, (110967/500000)⟩⟩]
def state90 : List Endpoint := [⟨478, true, (110967/500000)⟩, ⟨127, true, (165317/1000000)⟩, ⟨17, true, (62957/500000)⟩, ⟨567, false, (220821/1000000)⟩, ⟨468, true, (143739/1000000)⟩, ⟨456, true, (40111/250000)⟩, ⟨69, false, (550573/1000000)⟩, ⟨457, true, (150761/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨478, true, (110967/500000)⟩, ⟨127, true, (165317/1000000)⟩, ⟨17, true, (62957/500000)⟩, ⟨567, false, (220821/1000000)⟩, ⟨468, true, (143739/1000000)⟩, ⟨456, true, (40111/250000)⟩, ⟨69, false, (550573/1000000)⟩, ⟨457, true, (150761/1000000)⟩, ⟨578, false, (17577/40000)⟩, ⟨357, false, (412701/1000000)⟩, ⟨179, true, (33397/250000)⟩, ⟨378, false, (200787/500000)⟩, ⟨78, false, (8269/20000)⟩, ⟨37, false, (440523/1000000)⟩, ⟨135, false, (827799/1000000)⟩, ⟨123, true, (377797/1000000)⟩, ⟨157, false, (55673/200000)⟩, ⟨378, true, (332739/1000000)⟩, ⟨358, true, (31483/125000)⟩, ⟨359, true, (50521/125000)⟩, ⟨357, true, (85743/250000)⟩, ⟨347, true, (175633/500000)⟩, ⟨258, true, (74347/125000)⟩, ⟨235, true, (224433/500000)⟩, ⟨78, true, (34407/100000)⟩, ⟨18, true, (201603/500000)⟩, ⟨56, false, (16189/31250)⟩, ⟨34, true, (11561/20000)⟩, ⟨25, true, (84937/250000)⟩, ⟨568, true, (66321/250000)⟩, ⟨37, true, (86107/250000)⟩, ⟨27, true, (38437/250000)⟩, ⟨267, true, (80401/500000)⟩, ⟨46, true, (185221/1000000)⟩, ⟨157, true, (34519/250000)⟩, ⟨36, true, (265447/1000000)⟩, ⟨578, true, (340623/1000000)⟩, ⟨346, true, (63691/500000)⟩, ⟨256, true, (198451/1000000)⟩, ⟨79, true, (5781/40000)⟩, ⟨137, true, (199647/1000000)⟩, ⟨567, true, (39243/250000)⟩, ⟨368, true, (146739/1000000)⟩, ⟨59, true, (19801/125000)⟩, ⟨237, true, (66507/250000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 55, 56, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [9, 41, 63, 64, 76, 28, 31], ⟨26, true, (40573/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [10, 42, 64, 65, 14, 74], ⟨67, false, (221027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [11, 43, 65, 66, 25, 46], ⟨236, true, (161097/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [12, 44, 66, 67, 17, 19], ⟨156, false, (517447/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [15, 58, 46, 67, 17, 55], ⟨36, false, (42913/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [16, 59, 47, 68, 35, 29], ⟨67, true, (19931/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [17, 60, 48, 69, 27, 6], ⟨467, true, (66373/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [18, 61, 49, 70, 27, 43], ⟨567, true, (19789/125000)⟩⟩]
def state91 : List Endpoint := [⟨567, true, (19789/125000)⟩, ⟨467, true, (66373/500000)⟩, ⟨67, true, (19931/125000)⟩, ⟨36, false, (42913/125000)⟩, ⟨156, false, (517447/1000000)⟩, ⟨236, true, (161097/1000000)⟩, ⟨67, false, (221027/1000000)⟩, ⟨26, true, (40573/250000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [19, 62, 50, 71, 53, 16], ⟨568, false, (339973/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 65, 1, 43, 37, 84, 8], ⟨27, true, (155837/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [6, 66, 2, 44, 33, 25, 7], ⟨237, true, (69779/250000)⟩⟩, ⟨.polynomial 57, [1, 84, 79], ⟨25, true, (341837/1000000)⟩⟩, ⟨.polynomial 0, [42, 85, 32], ⟨35, true, (1951/2500)⟩⟩, ⟨.polynomial 58, [87, 86, 20], ⟨45, true, (336761/1000000)⟩⟩, ⟨.polynomial 87, [47, 85, 18], ⟨48, true, (10549/25000)⟩⟩, ⟨.polynomial 1, [88, 39, 51], ⟨58, true, (777693/1000000)⟩⟩]
def state92 : List Endpoint := [⟨58, true, (777693/1000000)⟩, ⟨48, true, (10549/25000)⟩, ⟨45, true, (336761/1000000)⟩, ⟨35, true, (1951/2500)⟩, ⟨25, true, (341837/1000000)⟩, ⟨237, true, (69779/250000)⟩, ⟨27, true, (155837/1000000)⟩, ⟨568, false, (339973/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 61, [10, 87, 70], ⟨78, true, (43181/125000)⟩⟩, ⟨.polynomial 88, [14, 55, 81], ⟨235, true, (113137/250000)⟩⟩, ⟨.polynomial 114, [86, 19, 52], ⟨125, true, (396393/1000000)⟩⟩, ⟨.polynomial 119, [56, 82, 12], ⟨347, true, (44141/125000)⟩⟩, ⟨.polynomial 66, [84, 83, 12], ⟨357, true, (43039/125000)⟩⟩, ⟨.polynomial 104, [61, 82, 31], ⟨139, true, (85247/200000)⟩⟩, ⟨.polynomial 105, [56, 14, 78], ⟨156, true, (97347/250000)⟩⟩, ⟨.polynomial 70, [79, 33, 76], ⟨169, true, (79897/250000)⟩⟩]
def state93 : List Endpoint := [⟨169, true, (79897/250000)⟩, ⟨156, true, (97347/250000)⟩, ⟨139, true, (85247/200000)⟩, ⟨357, true, (43039/125000)⟩, ⟨347, true, (44141/125000)⟩, ⟨125, true, (396393/1000000)⟩, ⟨235, true, (113137/250000)⟩, ⟨78, true, (43181/125000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 106, [100, 10, 12, 51, 76], ⟨24, true, (130587/500000)⟩⟩, ⟨.polynomial 6, [9, 97, 68, 50, 74], ⟨15, true, (155387/1000000)⟩⟩, ⟨.polynomial 107, [8, 89, 15, 90, 35], ⟨236, true, (41219/250000)⟩⟩, ⟨.polynomial 73, [15, 87, 13, 49, 77], ⟨245, true, (264791/1000000)⟩⟩, ⟨.polynomial 90, [15, 88, 14, 46, 78], ⟨345, true, (179573/1000000)⟩⟩, ⟨.polynomial 122, [28, 83, 100, 61, 27], ⟨268, true, (67973/500000)⟩⟩, ⟨.polynomial 120, [94, 86, 93, 7, 33], ⟨136, true, (5079/25000)⟩⟩, ⟨.polynomial 92, [95, 85, 94, 60, 34], ⟨368, true, (150893/1000000)⟩⟩]
def state94 : List Endpoint := [⟨368, true, (150893/1000000)⟩, ⟨136, true, (5079/25000)⟩, ⟨268, true, (67973/500000)⟩, ⟨345, true, (179573/1000000)⟩, ⟨245, true, (264791/1000000)⟩, ⟨236, true, (41219/250000)⟩, ⟨15, true, (155387/1000000)⟩, ⟨24, true, (130587/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 123, [105, 72, 34, 11, 45], ⟨157, true, (70281/500000)⟩⟩, ⟨.polynomial 77, [63, 87, 16, 96, 44], ⟨67, true, (159767/1000000)⟩⟩, ⟨.polynomial 94, [17, 87, 73, 88, 32], ⟨789, true, (103081/500000)⟩⟩, ⟨.polynomial 121, [15, 89, 98, 35, 46], ⟨467, true, (133177/1000000)⟩⟩, ⟨.polynomial 95, [15, 92, 99, 3, 39], ⟨137, true, (204207/1000000)⟩⟩, ⟨.polynomial 78, [16, 91, 100, 73, 48], ⟨567, true, (158623/1000000)⟩⟩, ⟨.polynomial 115, [23, 92, 109, 38, 50], ⟨468, true, (28967/200000)⟩⟩, ⟨.polynomial 124, [54, 112, 2, 27, 28, 13, 91], ⟨127, true, (16921/100000)⟩⟩]
def state95 : List Endpoint := [⟨127, true, (16921/100000)⟩, ⟨468, true, (28967/200000)⟩, ⟨567, true, (158623/1000000)⟩, ⟨137, true, (204207/1000000)⟩, ⟨467, true, (133177/1000000)⟩, ⟨789, true, (103081/500000)⟩, ⟨67, true, (159767/1000000)⟩, ⟨157, true, (70281/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨127, true, (16921/100000)⟩, ⟨468, true, (28967/200000)⟩, ⟨567, true, (158623/1000000)⟩, ⟨467, true, (133177/1000000)⟩, ⟨789, true, (103081/500000)⟩, ⟨67, true, (159767/1000000)⟩, ⟨157, true, (70281/500000)⟩, ⟨368, true, (150893/1000000)⟩, ⟨136, true, (5079/25000)⟩, ⟨268, true, (67973/500000)⟩, ⟨345, true, (179573/1000000)⟩, ⟨245, true, (264791/1000000)⟩, ⟨236, true, (41219/250000)⟩, ⟨15, true, (155387/1000000)⟩, ⟨24, true, (130587/500000)⟩, ⟨169, true, (79897/250000)⟩, ⟨139, true, (85247/200000)⟩, ⟨357, true, (43039/125000)⟩, ⟨125, true, (396393/1000000)⟩, ⟨235, true, (113137/250000)⟩, ⟨78, true, (43181/125000)⟩, ⟨58, true, (777693/1000000)⟩, ⟨48, true, (10549/25000)⟩, ⟨45, true, (336761/1000000)⟩, ⟨35, true, (1951/2500)⟩, ⟨25, true, (341837/1000000)⟩, ⟨237, true, (69779/250000)⟩, ⟨568, false, (339973/1000000)⟩, ⟨36, false, (42913/125000)⟩, ⟨156, false, (517447/1000000)⟩, ⟨26, true, (40573/250000)⟩, ⟨17, true, (62957/500000)⟩, ⟨456, true, (40111/250000)⟩, ⟨69, false, (550573/1000000)⟩, ⟨578, false, (17577/40000)⟩, ⟨357, false, (412701/1000000)⟩, ⟨378, false, (200787/500000)⟩, ⟨78, false, (8269/20000)⟩, ⟨37, false, (440523/1000000)⟩, ⟨135, false, (827799/1000000)⟩, ⟨123, true, (377797/1000000)⟩, ⟨378, true, (332739/1000000)⟩, ⟨359, true, (50521/125000)⟩, ⟨18, true, (201603/500000)⟩, ⟨56, false, (16189/31250)⟩, ⟨568, true, (66321/250000)⟩, ⟨37, true, (86107/250000)⟩, ⟨36, true, (265447/1000000)⟩, ⟨346, true, (63691/500000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35, 36, 39, 42, 45, 46, 48, 49, 51, 52, 53, 54, 55, 57, 59, 65, 66, 69, 70, 75, 77, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 21, [8, 76, 59, 24, 66, 13, 44], ⟨137, true, (204463/1000000)⟩⟩, ⟨.polynomial 109, [61, 47, 17, 77, 43, 32, 40], ⟨79, true, (148057/1000000)⟩⟩, ⟨.polynomial 80, [13, 10, 34, 42, 74, 70, 52], ⟨256, true, (25521/125000)⟩⟩, ⟨.polynomial 125, [26, 69, 79, 51, 80, 70, 31], ⟨457, true, (9433/62500)⟩⟩, ⟨.polynomial 97, [27, 11, 67, 51, 26, 71, 57], ⟨346, true, (4091/31250)⟩⟩, ⟨.polynomial 26, [81, 12, 25, 72, 26, 71, 33], ⟨578, true, (345131/1000000)⟩⟩, ⟨.polynomial 26, [82, 13, 26, 73, 27, 72, 40], ⟨36, true, (67409/250000)⟩⟩, ⟨.polynomial 81, [65, 53, 81, 6, 50, 73, 43], ⟨16, true, (110247/500000)⟩⟩]
def state96 : List Endpoint := [⟨16, true, (110247/500000)⟩, ⟨36, true, (67409/250000)⟩, ⟨578, true, (345131/1000000)⟩, ⟨346, true, (4091/31250)⟩, ⟨457, true, (9433/62500)⟩, ⟨256, true, (25521/125000)⟩, ⟨79, true, (148057/1000000)⟩, ⟨137, true, (204463/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 110, [22, 53, 80, 29, 38, 71, 60], ⟨46, true, (19021/100000)⟩⟩, ⟨.polynomial 116, [28, 68, 27, 75, 49, 11, 48], ⟨267, true, (20971/125000)⟩⟩, ⟨.polynomial 117, [35, 67, 81, 84, 86, 19, 37], ⟨27, true, (78069/500000)⟩⟩, ⟨.polynomial 33, [35, 68, 28, 85, 87, 18, 38], ⟨37, true, (348943/1000000)⟩⟩, ⟨.polynomial 33, [36, 69, 29, 86, 88, 19, 50], ⟨568, true, (16831/62500)⟩⟩, ⟨.polynomial 82, [80, 17, 78, 7, 55, 70, 49], ⟨569, true, (221273/1000000)⟩⟩, ⟨.polynomial 35, [3, 90, 85], ⟨25, true, (171069/500000)⟩⟩, ⟨.polynomial 101, [8, 6, 10], ⟨34, true, (295379/500000)⟩⟩]
def state97 : List Endpoint := [⟨34, true, (295379/500000)⟩, ⟨25, true, (171069/500000)⟩, ⟨569, true, (221273/1000000)⟩, ⟨568, true, (16831/62500)⟩, ⟨37, true, (348943/1000000)⟩, ⟨27, true, (78069/500000)⟩, ⟨267, true, (20971/125000)⟩, ⟨46, true, (19021/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 118, [71, 9, 83], ⟨56, false, (513859/1000000)⟩⟩, ⟨.polynomial 112, [5, 54, 58], ⟨38, true, (33529/125000)⟩⟩, ⟨.polynomial 37, [95, 94, 14], ⟨45, true, (10529/31250)⟩⟩, ⟨.polynomial 38, [10, 93, 20], ⟨48, true, (85609/200000)⟩⟩, ⟨.polynomial 41, [12, 94, 78], ⟨18, true, (203247/500000)⟩⟩, ⟨.polynomial 42, [26, 95, 78], ⟨78, true, (345767/1000000)⟩⟩, ⟨.polynomial 84, [34, 94, 17], ⟨234, true, (97197/250000)⟩⟩, ⟨.polynomial 44, [35, 20, 90], ⟨235, true, (115511/250000)⟩⟩]
def state98 : List Endpoint := [⟨235, true, (115511/250000)⟩, ⟨234, true, (97197/250000)⟩, ⟨78, true, (345767/1000000)⟩, ⟨18, true, (203247/500000)⟩, ⟨48, true, (85609/200000)⟩, ⟨45, true, (10529/31250)⟩, ⟨38, true, (33529/125000)⟩, ⟨56, false, (513859/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨235, true, (115511/250000)⟩, ⟨234, true, (97197/250000)⟩, ⟨78, true, (345767/1000000)⟩, ⟨18, true, (203247/500000)⟩, ⟨48, true, (85609/200000)⟩, ⟨45, true, (10529/31250)⟩, ⟨38, true, (33529/125000)⟩, ⟨56, false, (513859/1000000)⟩, ⟨34, true, (295379/500000)⟩, ⟨25, true, (171069/500000)⟩, ⟨569, true, (221273/1000000)⟩, ⟨568, true, (16831/62500)⟩, ⟨37, true, (348943/1000000)⟩, ⟨27, true, (78069/500000)⟩, ⟨267, true, (20971/125000)⟩, ⟨46, true, (19021/100000)⟩, ⟨16, true, (110247/500000)⟩, ⟨36, true, (67409/250000)⟩, ⟨578, true, (345131/1000000)⟩, ⟨346, true, (4091/31250)⟩, ⟨256, true, (25521/125000)⟩, ⟨79, true, (148057/1000000)⟩, ⟨137, true, (204463/1000000)⟩, ⟨127, true, (16921/100000)⟩, ⟨567, true, (158623/1000000)⟩, ⟨467, true, (133177/1000000)⟩, ⟨789, true, (103081/500000)⟩, ⟨67, true, (159767/1000000)⟩, ⟨157, true, (70281/500000)⟩, ⟨368, true, (150893/1000000)⟩, ⟨268, true, (67973/500000)⟩, ⟨345, true, (179573/1000000)⟩, ⟨169, true, (79897/250000)⟩, ⟨237, true, (69779/250000)⟩, ⟨156, false, (517447/1000000)⟩, ⟨456, true, (40111/250000)⟩, ⟨69, false, (550573/1000000)⟩, ⟨357, false, (412701/1000000)⟩, ⟨378, true, (332739/1000000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (109959/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 39, 50, 53, 56, 57, 59, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 126, [61, 23, 28], ⟨125, true, (100693/250000)⟩⟩, ⟨.polynomial 102, [21, 31, 12], ⟨258, true, (60941/100000)⟩⟩, ⟨.polynomial 46, [16, 32, 49], ⟨278, true, (198357/500000)⟩⟩, ⟨.polynomial 85, [22, 59, 28], ⟨347, true, (357089/1000000)⟩⟩, ⟨.polynomial 48, [61, 60, 28], ⟨357, true, (344623/1000000)⟩⟩, ⟨.polynomial 49, [62, 60, 15], ⟨359, true, (407273/1000000)⟩⟩, ⟨.polynomial 113, [43, 44, 24], ⟨358, true, (265169/1000000)⟩⟩, ⟨.polynomial 86, [63, 36, 54], ⟨378, true, (336893/1000000)⟩⟩]
def state99 : List Endpoint := [⟨378, true, (336893/1000000)⟩, ⟨358, true, (265169/1000000)⟩, ⟨359, true, (407273/1000000)⟩, ⟨357, true, (344623/1000000)⟩, ⟨347, true, (357089/1000000)⟩, ⟨278, true, (198357/500000)⟩, ⟨258, true, (60941/100000)⟩, ⟨125, true, (100693/250000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 51, [42, 32, 57], ⟨157, false, (8307/31250)⟩⟩, ⟨.polynomial 54, [10], ⟨123, true, (97197/250000)⟩⟩, ⟨.polynomial 56, [41], ⟨135, false, (820427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [56, 6, 77, 23, 56], ⟨37, false, (54859/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 7, 78, 24, 18, 55], ⟨78, false, (410411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [58, 8, 79, 25, 57, 52], ⟨378, false, (401537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 9, 80, 26, 18, 73, 67], ⟨478, true, (112367/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [22, 39, 42, 81, 80, 65, 47], ⟨179, true, (16751/125000)⟩⟩]
def state100 : List Endpoint := [⟨179, true, (16751/125000)⟩, ⟨478, true, (112367/500000)⟩, ⟨378, false, (401537/1000000)⟩, ⟨78, false, (410411/1000000)⟩, ⟨37, false, (54859/125000)⟩, ⟨135, false, (820427/1000000)⟩, ⟨123, true, (97197/250000)⟩, ⟨157, false, (8307/31250)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [59, 34, 18, 82, 61, 9], ⟨357, false, (51199/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [60, 35, 19, 83, 60], ⟨578, false, (13679/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 64, 39, 45, 23, 53, 70], ⟨457, true, (152339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 66, 83, 46, 24, 0, 72], ⟨456, true, (4043/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [7, 67, 84, 47, 24, 5], ⟨468, true, (147921/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [62, 47, 81, 18, 89, 24, 86], ⟨17, true, (126263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 73, 44, 18, 12, 85], ⟨127, true, (5297/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [6, 47, 79, 80, 92, 32, 36], ⟨26, true, (163903/1000000)⟩⟩]
def state101 : List Endpoint := [⟨26, true, (163903/1000000)⟩, ⟨127, true, (5297/31250)⟩, ⟨17, true, (126263/1000000)⟩, ⟨468, true, (147921/1000000)⟩, ⟨456, true, (4043/25000)⟩, ⟨457, true, (152339/1000000)⟩, ⟨578, false, (13679/31250)⟩, ⟨357, false, (51199/125000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨26, true, (163903/1000000)⟩, ⟨127, true, (5297/31250)⟩, ⟨17, true, (126263/1000000)⟩, ⟨468, true, (147921/1000000)⟩, ⟨456, true, (4043/25000)⟩, ⟨457, true, (152339/1000000)⟩, ⟨578, false, (13679/31250)⟩, ⟨357, false, (51199/125000)⟩, ⟨179, true, (16751/125000)⟩, ⟨378, false, (401537/1000000)⟩, ⟨37, false, (54859/125000)⟩, ⟨135, false, (820427/1000000)⟩, ⟨123, true, (97197/250000)⟩, ⟨157, false, (8307/31250)⟩, ⟨378, true, (336893/1000000)⟩, ⟨359, true, (407273/1000000)⟩, ⟨357, true, (344623/1000000)⟩, ⟨258, true, (60941/100000)⟩, ⟨125, true, (100693/250000)⟩, ⟨235, true, (115511/250000)⟩, ⟨78, true, (345767/1000000)⟩, ⟨34, true, (295379/500000)⟩, ⟨25, true, (171069/500000)⟩, ⟨568, true, (16831/62500)⟩, ⟨37, true, (348943/1000000)⟩, ⟨267, true, (20971/125000)⟩, ⟨46, true, (19021/100000)⟩, ⟨16, true, (110247/500000)⟩, ⟨36, true, (67409/250000)⟩, ⟨578, true, (345131/1000000)⟩, ⟨256, true, (25521/125000)⟩, ⟨79, true, (148057/1000000)⟩, ⟨137, true, (204463/1000000)⟩, ⟨567, true, (158623/1000000)⟩, ⟨157, true, (70281/500000)⟩, ⟨368, true, (150893/1000000)⟩, ⟨237, true, (69779/250000)⟩, ⟨358, false, (22258270271/50000000000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (2262180569/5000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 26, 32, 33, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 48, 52, 53, 57, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 90, 91, 92, 93] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [7, 33, 51, 52, 10, 58], ⟨67, false, (10923/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [8, 34, 52, 53, 20, 37], ⟨236, true, (42071/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [9, 35, 53, 54, 14, 20, 3], ⟨126, true, (30739/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [10, 36, 54, 55, 14, 16], ⟨156, false, (25411/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [13, 48, 39, 55, 14, 45], ⟨36, false, (342551/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [14, 49, 40, 56, 29, 25], ⟨67, true, (160901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,7, false⟩, [15, 50, 41, 57, 22, 35], ⟨567, true, (159753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 51, 42, 58, 44, 13], ⟨568, false, (169633/500000)⟩⟩]
def state102 : List Endpoint := [⟨568, false, (169633/500000)⟩, ⟨567, true, (159753/1000000)⟩, ⟨67, true, (160901/1000000)⟩, ⟨36, false, (342551/1000000)⟩, ⟨156, false, (25411/50000)⟩, ⟨126, true, (30739/100000)⟩, ⟨236, true, (42071/250000)⟩, ⟨67, false, (10923/50000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [4, 54, 1, 42, 30, 68, 8], ⟨27, true, (791/5000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [5, 55, 2, 43, 28, 21, 7], ⟨237, true, (36419/125000)⟩⟩, ⟨.polynomial 57, [1, 68, 65], ⟨25, true, (1721/5000)⟩⟩, ⟨.polynomial 0, [35, 69, 27], ⟨35, true, (393283/500000)⟩⟩, ⟨.polynomial 58, [71, 70, 17], ⟨45, true, (338339/1000000)⟩⟩, ⟨.polynomial 87, [39, 70, 16], ⟨48, true, (431131/1000000)⟩⟩, ⟨.polynomial 1, [72, 34, 43], ⟨58, true, (391949/500000)⟩⟩, ⟨.polynomial 127, [9, 46, 58], ⟨69, true, (200979/500000)⟩⟩]
def state103 : List Endpoint := [⟨69, true, (200979/500000)⟩, ⟨58, true, (391949/500000)⟩, ⟨48, true, (431131/1000000)⟩, ⟨45, true, (338339/1000000)⟩, ⟨35, true, (393283/500000)⟩, ⟨25, true, (1721/5000)⟩, ⟨237, true, (36419/125000)⟩, ⟨27, true, (791/5000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 61, [10, 73, 60], ⟨78, true, (346901/1000000)⟩⟩, ⟨.polynomial 88, [15, 47, 69], ⟨235, true, (116363/250000)⟩⟩, ⟨.polynomial 63, [8, 72, 67], ⟨239, true, (59669/125000)⟩⟩, ⟨.polynomial 66, [71, 70, 12], ⟨357, true, (345753/1000000)⟩⟩, ⟨.polynomial 104, [52, 69, 28], ⟨139, true, (431471/1000000)⟩⟩, ⟨.polynomial 106, [82, 8, 10, 42, 63], ⟨24, true, (26789/100000)⟩⟩, ⟨.polynomial 107, [4, 73, 12, 74, 29], ⟨236, true, (42959/250000)⟩⟩, ⟨.polynomial 73, [12, 71, 10, 40, 63], ⟨245, true, (135881/500000)⟩⟩]
def state104 : List Endpoint := [⟨245, true, (135881/500000)⟩, ⟨236, true, (42959/250000)⟩, ⟨24, true, (26789/100000)⟩, ⟨139, true, (431471/1000000)⟩, ⟨357, true, (345753/1000000)⟩, ⟨239, true, (59669/125000)⟩, ⟨235, true, (116363/250000)⟩, ⟨78, true, (346901/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨245, true, (135881/500000)⟩, ⟨236, true, (42959/250000)⟩, ⟨24, true, (26789/100000)⟩, ⟨139, true, (431471/1000000)⟩, ⟨357, true, (345753/1000000)⟩, ⟨239, true, (59669/125000)⟩, ⟨78, true, (346901/1000000)⟩, ⟨69, true, (200979/500000)⟩, ⟨58, true, (391949/500000)⟩, ⟨48, true, (431131/1000000)⟩, ⟨45, true, (338339/1000000)⟩, ⟨35, true, (393283/500000)⟩, ⟨568, false, (169633/500000)⟩, ⟨36, false, (342551/1000000)⟩, ⟨126, true, (30739/100000)⟩, ⟨67, false, (10923/50000)⟩, ⟨26, true, (163903/1000000)⟩, ⟨17, true, (126263/1000000)⟩, ⟨456, true, (4043/25000)⟩, ⟨578, false, (13679/31250)⟩, ⟨357, false, (51199/125000)⟩, ⟨378, false, (401537/1000000)⟩, ⟨37, false, (54859/125000)⟩, ⟨135, false, (820427/1000000)⟩, ⟨123, true, (97197/250000)⟩, ⟨378, true, (336893/1000000)⟩, ⟨359, true, (407273/1000000)⟩, ⟨568, true, (16831/62500)⟩, ⟨37, true, (348943/1000000)⟩, ⟨267, true, (20971/125000)⟩, ⟨16, true, (110247/500000)⟩, ⟨36, true, (67409/250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (10380609021/12600200000)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 16, 19, 21, 23, 24, 26, 28, 30, 31, 33, 34, 35, 36, 38, 39, 47, 48, 49, 51, 52, 62, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 80, 81, 82] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 122, [16, 36, 46, 29, 15], ⟨268, true, (70597/500000)⟩⟩, ⟨.polynomial 128, [32, 39, 31, 43, 16], ⟨136, true, (208651/1000000)⟩⟩, ⟨.polynomial 76, [33, 38, 48, 44, 17], ⟨368, true, (19297/125000)⟩⟩, ⟨.polynomial 129, [49, 38, 10, 39, 18], ⟨689, true, (210707/1000000)⟩⟩, ⟨.polynomial 77, [32, 40, 10, 46, 25], ⟨67, true, (40291/250000)⟩⟩, ⟨.polynomial 109, [44, 33, 8, 52, 31, 22, 28], ⟨79, true, (151143/1000000)⟩⟩, ⟨.polynomial 80, [6, 4, 24, 30, 51, 50, 38], ⟨256, true, (13129/62500)⟩⟩, ⟨.polynomial 97, [17, 4, 47, 38, 16, 50, 41], ⟨346, true, (26789/200000)⟩⟩]
def state105 : List Endpoint := [⟨346, true, (26789/200000)⟩, ⟨256, true, (13129/62500)⟩, ⟨79, true, (151143/1000000)⟩, ⟨67, true, (40291/250000)⟩, ⟨689, true, (210707/1000000)⟩, ⟨368, true, (19297/125000)⟩, ⟨136, true, (208651/1000000)⟩, ⟨268, true, (70597/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 26, [55, 5, 14, 51, 16, 50, 21], ⟨578, true, (69783/200000)⟩⟩, ⟨.polynomial 26, [56, 6, 15, 52, 17, 51, 28], ⟨36, true, (273049/1000000)⟩⟩, ⟨.polynomial 110, [12, 37, 55, 18, 26, 50, 43], ⟨46, true, (194559/1000000)⟩⟩, ⟨.polynomial 33, [22, 47, 15, 57, 58, 8, 23], ⟨37, true, (35271/100000)⟩⟩, ⟨.polynomial 33, [23, 48, 16, 58, 59, 9, 34], ⟨568, true, (272659/1000000)⟩⟩, ⟨.polynomial 101, [3, 2, 5], ⟨34, true, (601553/1000000)⟩⟩, ⟨.polynomial 36, [2, 61, 18], ⟨35, true, (791463/1000000)⟩⟩, ⟨.polynomial 40, [62, 21, 6], ⟨58, true, (49301/62500)⟩⟩]
def state106 : List Endpoint := [⟨58, true, (49301/62500)⟩, ⟨35, true, (791463/1000000)⟩, ⟨34, true, (601553/1000000)⟩, ⟨568, true, (272659/1000000)⟩, ⟨37, true, (35271/100000)⟩, ⟨46, true, (194559/1000000)⟩, ⟨36, true, (273049/1000000)⟩, ⟨578, true, (69783/200000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨58, true, (49301/62500)⟩, ⟨35, true, (791463/1000000)⟩, ⟨34, true, (601553/1000000)⟩, ⟨568, true, (272659/1000000)⟩, ⟨578, true, (69783/200000)⟩, ⟨346, true, (26789/200000)⟩, ⟨256, true, (13129/62500)⟩, ⟨79, true, (151143/1000000)⟩, ⟨67, true, (40291/250000)⟩, ⟨689, true, (210707/1000000)⟩, ⟨368, true, (19297/125000)⟩, ⟨268, true, (70597/500000)⟩, ⟨236, true, (42959/250000)⟩, ⟨239, true, (59669/125000)⟩, ⟨126, true, (30739/100000)⟩, ⟨357, false, (51199/125000)⟩, ⟨378, true, (336893/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 30, 36, 41, 51, 53, 57, 59, 61, 62] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 43, [8, 7, 17], ⟨69, true, (405307/1000000)⟩⟩, ⟨.polynomial 130, [23, 0, 10], ⟨89, true, (354507/500000)⟩⟩, ⟨.polynomial 84, [14, 23, 7], ⟨234, true, (398781/1000000)⟩⟩, ⟨.polynomial 44, [15, 9, 23], ⟨235, true, (4749/10000)⟩⟩, ⟨.polynomial 102, [10, 15, 7], ⟨258, true, (623917/1000000)⟩⟩, ⟨.polynomial 131, [19, 16, 23], ⟨128, true, (33849/62500)⟩⟩, ⟨.polynomial 113, [21, 22, 10], ⟨358, true, (34527/125000)⟩⟩, ⟨.polynomial 132, [17, 26, 16], ⟨389, true, (458083/1000000)⟩⟩]
def state107 : List Endpoint := [⟨389, true, (458083/1000000)⟩, ⟨358, true, (34527/125000)⟩, ⟨128, true, (33849/62500)⟩, ⟨258, true, (623917/1000000)⟩, ⟨235, true, (4749/10000)⟩, ⟨234, true, (398781/1000000)⟩, ⟨89, true, (354507/500000)⟩, ⟨69, true, (405307/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-601553/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-791463/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-49301/62500),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-354507/500000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-398781/1000000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-4749/10000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-59669/125000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-623917/1000000),[])]
def factor8 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-33849/62500),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-34527/125000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-458083/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state107, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (601553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((601553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (791463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((791463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (49301/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((49301/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (354507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((354507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (398781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((398781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (4749/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((4749/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (59669/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((59669/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (623917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((623917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (33849/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((33849/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (34527/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((34527/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (458083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((458083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(56771/125000)), ((31/251),(175803/500000)), ((142353/200000),(198113/250000)), ((618143/1000000),(220/251)), ((109959/200000),(809081/1000000)), ((578023/1000000),(220/251)), ((233229/500000),(729471/1000000)), ((255667/1000000),(515437/1000000)), ((43301/200000),(549539/1000000)), ((450093/1000000),(156699/200000)), ((471073/500000),1), ((31/251),(282981/1000000)), ((31/251),(987/2000)), ((832519/1000000),1)]

def box0 : Box := [((31/251),(56771/125000)), ((31/251),(80319/200000)), ((142353/200000),(220/251)), ((618143/1000000),(220/251)), ((109959/200000),(220/251)), ((109959/200000),(220/251)), ((233229/500000),(729471/1000000)), ((255667/1000000),(515437/1000000)), ((43301/200000),(549539/1000000)), ((450093/1000000),(156699/200000)), ((899967/1000000),1), ((31/251),(282981/1000000)), ((31/251),(987/2000)), ((832519/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(618143/1000000)⟩, ⟨1,2,true,(142353/200000)⟩, ⟨2,10,true,(899967/1000000)⟩, ⟨2,11,false,(282981/1000000)⟩, ⟨3,0,false,(56771/125000)⟩, ⟨3,13,true,(832519/1000000)⟩, ⟨4,1,false,(210761/500000)⟩, ⟨5,1,false,(80319/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,1,false,(399143/1000000)⟩, ⟨7,1,false,(175803/500000)⟩, ⟨8,5,true,(578023/1000000)⟩, ⟨9,2,false,(198113/250000)⟩, ⟨9,4,false,(809081/1000000)⟩, ⟨9,10,true,(471073/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state107, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state107, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  exact coordinate_false p hbox hs hstate107


end Stage1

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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmmmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmppp
