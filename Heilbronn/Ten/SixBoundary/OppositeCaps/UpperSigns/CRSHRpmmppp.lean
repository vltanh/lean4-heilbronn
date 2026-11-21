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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpp

/-! The scalar contradiction of the CR/SH route Rpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmppp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-7796199909/100000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45387969767/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-8990153739/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((67118174823/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25918589127/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-50285871933/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-47317167889/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-138616581/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5763732111/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((30349/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1430241233/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht11 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht22
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb22 = some (Bracket.fact (6,2,9) false))
  let tb23 := (Bracket.fact (6,2,9) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨169, false, (165203709273/343750000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨389, false, (20609044893/31250000000)⟩, ⟨138, false, (131650773651/200000000000)⟩, ⟨349, false, (185026548691/250000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨289, false, (437133/500000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨37, true, (45387969767/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩, ⟨28, true, (50256044667/500000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (165203709273/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((165203709273/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (1083670897/2200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1083670897/2200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (21660853103/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((21660853103/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (20609044893/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((20609044893/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (131650773651/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((131650773651/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (185026548691/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((185026548691/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92737/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92737/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (437133/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((437133/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (434060644561/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((434060644561/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (4660891767/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((4660891767/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (147231/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((147231/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (122075553033/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((122075553033/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (83121609691/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83121609691/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (147231/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((147231/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107263/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107263/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (18339146897/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-18339146897/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (94007277129/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-94007277129/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (45387969767/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45387969767/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107263/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107263/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (11573794201/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11573794201/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (50256044667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-50256044667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,9⟩
def clause : Clause := [[(-1,[34, 69]), (1,[36, 49]), (-1,[39, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,8,9⟩
def clause : Clause := [[(-1,[46, 89]), (-1,[48, 69]), (1,[49, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (1,[69, 479]), (-1,[79, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(1,[136, 49]), (-1,[169, 34]), (-1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(-1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (1,[368, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(-1,[168, 49]), (1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 7 0 4 8 9
def clause : Clause := [[(-1,[48, 179]), (-1,[489, 17]), (-1,[89, 147]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 8 0 3 4 6
def clause : Clause := [[(-1,[34, 168]), (1,[346, 18]), (-1,[46, 138]), (-1,[36, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 0 4 6 9
def clause : Clause := [[(-1,[46, 189]), (1,[469, 18]), (-1,[69, 148]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 4 8 9
def clause : Clause := [[(-1,[48, 679]), (-1,[489, 67]), (1,[89, 467]), (-1,[49, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 4 5 1 7
def clause : Clause := [[(-1,[145, 679]), (-1,[157, 469]), (-1,[147, 569]), (1,[457, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 4 6
def clause : Clause := [[(-1,[34, 679]), (-1,[346, 79]), (-1,[46, 379]), (1,[36, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 4 1 6
def clause : Clause := [[(-1,[14, 679]), (-1,[146, 79]), (1,[16, 479]), (-1,[46, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 0 3 4 6
def clause : Clause := [[(-1,[34, 689]), (1,[346, 89]), (-1,[46, 389]), (-1,[36, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (1,6,8,4,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 8 0 3 4 6
def clause : Clause := [[(-1,[34, 678]), (1,[346, 78]), (-1,[46, 378]), (-1,[36, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (5,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(1,[145, 167]), (-1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,4,1,9)
def clause : Clause := [[(-1,[14]), (1,[19]), (1,[49]), (-1,[149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (-1,[189]), (1,[169]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (1,[67, 479]), (-1,[79, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(1,[367, 49]), (-1,[679, 34]), (-1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (1,[689, 47]), (-1,[679, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 0 3 6 7
def clause : Clause := [[(-1,[36, 147]), (-1,[367, 14]), (1,[67, 134]), (-1,[37, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,8,4,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by
      have h := p.upper_area.2
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [59, 47, 36], ⟨39, true, (367551/1000000)⟩⟩, ⟨.polynomial 1, [13, 57, 28], ⟨69, false, (645217/1000000)⟩⟩, ⟨.polynomial 2, [14, 49, 28], ⟨47, false, (645217/1000000)⟩⟩, ⟨.polynomial 3, [5, 33, 28], ⟨457, false, (177761/500000)⟩⟩, ⟨.polynomial 4, [5, 34, 22], ⟨479, false, (153289/500000)⟩⟩, ⟨.polynomial 5, [66, 53, 4, 61, 17], ⟨36, true, (69121/500000)⟩⟩, ⟨.polynomial 6, [62, 52, 60, 54, 18], ⟨68, true, (108863/1000000)⟩⟩, ⟨.polynomial 7, [68, 40, 65, 50, 13], ⟨48, true, (33363/250000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (33363/250000)⟩, ⟨68, true, (108863/1000000)⟩, ⟨36, true, (69121/500000)⟩, ⟨479, false, (153289/500000)⟩, ⟨457, false, (177761/500000)⟩, ⟨47, false, (645217/1000000)⟩, ⟨69, false, (645217/1000000)⟩, ⟨39, true, (367551/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 40, 61, 41, 22], ⟨489, true, (55763/500000)⟩⟩, ⟨.polynomial 9, [65, 38, 62, 40, 22], ⟨469, true, (122921/1000000)⟩⟩, ⟨.polynomial 10, [54, 43, 53, 44, 16], ⟨148, true, (73957/500000)⟩⟩, ⟨.polynomial 11, [55, 36, 53, 41, 13], ⟨137, true, (42711/250000)⟩⟩, ⟨.polynomial 12, [67, 37, 64, 42, 8], ⟨17, true, (9731/100000)⟩⟩, ⟨.polynomial 13, [75, 48, 59, 58, 20], ⟨38, true, (1059/10000)⟩⟩, ⟨.polynomial 14, [67, 29, 61, 4, 12], ⟨479, true, (29437/250000)⟩⟩, ⟨.polynomial 15, [34, 76, 53, 72, 55, 71, 27], ⟨136, true, (3191/20000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (3191/20000)⟩, ⟨479, true, (29437/250000)⟩, ⟨38, true, (1059/10000)⟩, ⟨17, true, (9731/100000)⟩, ⟨137, true, (42711/250000)⟩, ⟨148, true, (73957/500000)⟩, ⟨469, true, (122921/1000000)⟩, ⟨489, true, (55763/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 8, 32, 77, 53, 72, 13], ⟨368, true, (20231/200000)⟩⟩, ⟨.polynomial 17, [37, 70, 34, 73, 36, 9, 30], ⟨689, true, (86749/500000)⟩⟩, ⟨.polynomial 18, [38, 71, 46, 67, 7, 66, 26], ⟨146, true, (65923/500000)⟩⟩, ⟨.polynomial 19, [39, 18, 12, 59, 69, 57, 22], ⟨16, true, (13723/100000)⟩⟩, ⟨.polynomial 20, [35, 77, 67, 1, 68, 50, 21], ⟨67, true, (32561/250000)⟩⟩, ⟨.polynomial 21, [13, 40, 12, 1, 74, 41, 29], ⟨146, true, (26973/200000)⟩⟩, ⟨.polynomial 22, [14, 40, 13, 9, 68, 52, 34], ⟨178, true, (21127/200000)⟩⟩, ⟨.polynomial 23, [84, 43, 79, 64, 17, 12, 33], ⟨346, true, (12447/125000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (12447/125000)⟩, ⟨178, true, (21127/200000)⟩, ⟨146, true, (26973/200000)⟩, ⟨67, true, (32561/250000)⟩, ⟨16, true, (13723/100000)⟩, ⟨146, true, (65923/500000)⟩, ⟨689, true, (86749/500000)⟩, ⟨368, true, (20231/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 41, 72, 13, 77, 44, 34], ⟨469, true, (178979/1000000)⟩⟩, ⟨.polynomial 25, [17, 40, 16, 4, 78, 41, 33], ⟨467, true, (843/8000)⟩⟩, ⟨.polynomial 26, [60, 41, 51, 1, 56, 49, 26], ⟨457, true, (5331/50000)⟩⟩, ⟨.polynomial 27, [88, 42, 3, 74, 83, 63, 22], ⟨36, true, (14619/100000)⟩⟩, ⟨.polynomial 28, [85, 43, 6, 75, 84, 46, 23], ⟨16, true, (38439/250000)⟩⟩, ⟨.polynomial 29, [90, 11, 85, 64, 1, 20, 37], ⟨346, true, (1664/15625)⟩⟩, ⟨.polynomial 30, [86, 1, 8], ⟨14, true, (381621/1000000)⟩⟩, ⟨.polynomial 31, [83, 18, 56], ⟨15, true, (28331/100000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (28331/100000)⟩, ⟨14, true, (381621/1000000)⟩, ⟨346, true, (1664/15625)⟩, ⟨16, true, (38439/250000)⟩, ⟨36, true, (14619/100000)⟩, ⟨457, true, (5331/50000)⟩, ⟨467, true, (843/8000)⟩, ⟨469, true, (178979/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨15, true, (28331/100000)⟩, ⟨14, true, (381621/1000000)⟩, ⟨346, true, (1664/15625)⟩, ⟨16, true, (38439/250000)⟩, ⟨457, true, (5331/50000)⟩, ⟨467, true, (843/8000)⟩, ⟨469, true, (178979/1000000)⟩, ⟨178, true, (21127/200000)⟩, ⟨67, true, (32561/250000)⟩, ⟨689, true, (86749/500000)⟩, ⟨368, true, (20231/200000)⟩, ⟨136, true, (3191/20000)⟩, ⟨479, true, (29437/250000)⟩, ⟨38, true, (1059/10000)⟩, ⟨17, true, (9731/100000)⟩, ⟨137, true, (42711/250000)⟩, ⟨148, true, (73957/500000)⟩, ⟨489, true, (55763/500000)⟩, ⟨48, true, (33363/250000)⟩, ⟨68, true, (108863/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨389, false, (20609044893/31250000000)⟩, ⟨138, false, (131650773651/200000000000)⟩, ⟨349, false, (185026548691/250000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 60, 62, 64, 65, 68, 70, 71, 74, 75, 76, 78, 79, 81, 83, 84, 85, 88, 90, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 19, 34], ⟨78, true, (332107/1000000)⟩⟩, ⟨.polynomial 33, [9, 54, 34], ⟨69, true, (79061/250000)⟩⟩, ⟨.polynomial 34, [4, 50, 7], ⟨347, true, (304871/1000000)⟩⟩, ⟨.polynomial 35, [14, 13, 40], ⟨138, true, (70741/200000)⟩⟩, ⟨.polynomial 36, [19, 50, 39], ⟨139, true, (89211/250000)⟩⟩, ⟨.polynomial 37, [9, 48, 46], ⟨145, true, (14631/50000)⟩⟩, ⟨.polynomial 38, [49, 18, 41], ⟨149, true, (75937/250000)⟩⟩, ⟨.polynomial 39, [43, 27], ⟨146, true, (7233/50000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (7233/50000)⟩, ⟨149, true, (75937/250000)⟩, ⟨145, true, (14631/50000)⟩, ⟨139, true, (89211/250000)⟩, ⟨138, true, (70741/200000)⟩, ⟨347, true, (304871/1000000)⟩, ⟨69, true, (79061/250000)⟩, ⟨78, true, (332107/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8], ⟨13, true, (28331/100000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (35369/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,9, false⟩, [41, 2, 13, 68, 40, 64], ⟨69, false, (275559/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [42, 3, 14, 69, 72, 62], ⟨346, true, (114779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [43, 4, 15, 70, 25, 62, 8], ⟨368, true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [44, 5, 16, 71, 68, 57, 53], ⟨569, true, (2591/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [45, 6, 17, 72, 41, 34], ⟨169, false, (208409/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, true⟩, [45, 21, 13, 73, 16, 69], ⟨16, true, (38899/250000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (38899/250000)⟩, ⟨169, false, (208409/500000)⟩, ⟨569, true, (2591/20000)⟩, ⟨368, true, (12847/100000)⟩, ⟨346, true, (114779/1000000)⟩, ⟨69, false, (275559/500000)⟩, ⟨134, false, (35369/50000)⟩, ⟨13, true, (28331/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,8, false⟩, [46, 22, 14, 74, 34, 68], ⟨68, true, (6421/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [46, 58, 31, 73, 35, 62, 33], ⟨478, true, (10753/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [46, 55, 1, 2, 77, 12, 63], ⟨456, true, (81789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [47, 56, 2, 3, 76, 12, 36], ⟨469, true, (218643/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 53, 73, 28, 79, 1, 64], ⟨457, true, (15267/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [10, 54, 74, 29, 78, 1], ⟨479, true, (77003/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [11, 55, 75, 30, 74, 31], ⟨789, true, (36597/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,8, true⟩, [49, 0, 76, 22, 49], ⟨78, false, (314367/500000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (314367/500000)⟩, ⟨789, true, (36597/250000)⟩, ⟨479, true, (77003/500000)⟩, ⟨457, true, (15267/100000)⟩, ⟨469, true, (218643/1000000)⟩, ⟨456, true, (81789/500000)⟩, ⟨478, true, (10753/100000)⟩, ⟨68, true, (6421/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [48, 4, 71, 12, 15, 25, 78], ⟨16, true, (185489/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [48, 62, 12, 36, 22, 68, 7], ⟨467, true, (25291/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 67, 69, 5, 87, 86, 17], ⟨37, true, (327797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [48, 68, 70, 6, 28, 27], ⟨17, true, (57097/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [49, 69, 71, 7, 53, 18], ⟨347, false, (136011/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 64, 7, 72, 71, 66, 38], ⟨678, true, (54099/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [15, 63, 65, 68, 24, 11, 74], ⟨457, true, (76643/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [16, 64, 66, 69, 47, 73, 48], ⟨478, true, (21877/200000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (21877/200000)⟩, ⟨457, true, (76643/500000)⟩, ⟨678, true, (54099/500000)⟩, ⟨347, false, (136011/250000)⟩, ⟨17, true, (57097/500000)⟩, ⟨37, true, (327797/1000000)⟩, ⟨467, true, (25291/200000)⟩, ⟨16, true, (185489/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (21877/200000)⟩, ⟨457, true, (76643/500000)⟩, ⟨678, true, (54099/500000)⟩, ⟨347, false, (136011/250000)⟩, ⟨17, true, (57097/500000)⟩, ⟨37, true, (327797/1000000)⟩, ⟨467, true, (25291/200000)⟩, ⟨16, true, (185489/1000000)⟩, ⟨78, false, (314367/500000)⟩, ⟨789, true, (36597/250000)⟩, ⟨469, true, (218643/1000000)⟩, ⟨68, true, (6421/50000)⟩, ⟨169, false, (208409/500000)⟩, ⟨569, true, (2591/20000)⟩, ⟨368, true, (12847/100000)⟩, ⟨146, true, (7233/50000)⟩, ⟨139, true, (89211/250000)⟩, ⟨69, true, (79061/250000)⟩, ⟨178, true, (21127/200000)⟩, ⟨689, true, (86749/500000)⟩, ⟨489, true, (55763/500000)⟩, ⟨48, true, (33363/250000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨389, false, (20609044893/31250000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 18, 19, 24, 27, 30, 39, 41, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [5, 52, 45], ⟨39, true, (513797/1000000)⟩⟩, ⟨.polynomial 42, [58, 8, 16], ⟨14, true, (423149/1000000)⟩⟩, ⟨.polynomial 1, [32, 59, 12], ⟨69, false, (259787/500000)⟩⟩, ⟨.polynomial 43, [58, 7, 43], ⟨15, true, (150097/500000)⟩⟩, ⟨.polynomial 44, [11, 15, 40], ⟨18, true, (406909/1000000)⟩⟩, ⟨.polynomial 45, [52, 19, 7], ⟨378, true, (82417/250000)⟩⟩, ⟨.polynomial 3, [7, 48, 46], ⟨145, true, (169643/500000)⟩⟩, ⟨.polynomial 46, [25, 41, 16], ⟨189, true, (345023/1000000)⟩⟩]
def state8 : List Endpoint := [⟨189, true, (345023/1000000)⟩, ⟨145, true, (169643/500000)⟩, ⟨378, true, (82417/250000)⟩, ⟨18, true, (406909/1000000)⟩, ⟨15, true, (150097/500000)⟩, ⟨69, false, (259787/500000)⟩, ⟨14, true, (423149/1000000)⟩, ⟨39, true, (513797/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [68, 25, 7, 65, 38], ⟨36, true, (167569/1000000)⟩⟩, ⟨.polynomial 10, [59, 53, 58, 2, 34], ⟨148, true, (32001/200000)⟩⟩, ⟨.polynomial 47, [8, 50, 6, 52, 33], ⟨17, true, (4969/40000)⟩⟩, ⟨.polynomial 14, [67, 44, 63, 21, 8], ⟨479, true, (40839/250000)⟩⟩, ⟨.polynomial 48, [64, 31, 63, 45, 9], ⟨789, true, (6211/40000)⟩⟩, ⟨.polynomial 15, [48, 73, 59, 11, 29, 70, 43], ⟨136, true, (46097/250000)⟩⟩, ⟨.polynomial 17, [50, 70, 6, 71, 49, 35, 45], ⟨689, true, (181839/1000000)⟩⟩, ⟨.polynomial 49, [72, 9, 56, 20, 36, 62, 18], ⟨68, true, (169/1250)⟩⟩]
def state9 : List Endpoint := [⟨68, true, (169/1250)⟩, ⟨689, true, (181839/1000000)⟩, ⟨136, true, (46097/250000)⟩, ⟨789, true, (6211/40000)⟩, ⟨479, true, (40839/250000)⟩, ⟨17, true, (4969/40000)⟩, ⟨148, true, (32001/200000)⟩, ⟨36, true, (167569/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [52, 15, 0, 32, 11, 62, 40], ⟨16, true, (202991/1000000)⟩⟩, ⟨.polynomial 20, [50, 15, 69, 32, 34, 59, 39], ⟨67, true, (166911/1000000)⟩⟩, ⟨.polynomial 26, [11, 51, 58, 28, 60, 31, 30], ⟨457, true, (153389/1000000)⟩⟩, ⟨.polynomial 50, [79, 21, 76, 13, 10, 19, 27], ⟨346, true, (127709/1000000)⟩⟩, ⟨.polynomial 30, [77, 3, 35], ⟨14, true, (440651/1000000)⟩⟩, ⟨.polynomial 51, [78, 3, 27], ⟨47, true, (193183/500000)⟩⟩, ⟨.polynomial 31, [77, 11, 62], ⟨15, true, (12409/40000)⟩⟩, ⟨.polynomial 33, [5, 75, 56], ⟨69, true, (352911/1000000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (352911/1000000)⟩, ⟨15, true, (12409/40000)⟩, ⟨47, true, (193183/500000)⟩, ⟨14, true, (440651/1000000)⟩, ⟨346, true, (127709/1000000)⟩, ⟨457, true, (153389/1000000)⟩, ⟨67, true, (166911/1000000)⟩, ⟨16, true, (202991/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [0, 50, 9], ⟨68, false, (83343/250000)⟩⟩, ⟨.polynomial 53, [77, 51, 12], ⟨78, false, (619847/1000000)⟩⟩, ⟨.polynomial 35, [12, 40, 62], ⟨138, true, (202929/500000)⟩⟩, ⟨.polynomial 37, [8, 69, 67], ⟨145, true, (339389/1000000)⟩⟩, ⟨.polynomial 38, [70, 16, 62], ⟨149, true, (87339/250000)⟩⟩, ⟨.polynomial 54, [23, 3], ⟨38, true, (64959/500000)⟩⟩, ⟨.polynomial 40, [7], ⟨13, true, (12409/40000)⟩⟩, ⟨.polynomial 41, [3], ⟨134, false, (660611/1000000)⟩⟩]
def state11 : List Endpoint := [⟨134, false, (660611/1000000)⟩, ⟨13, true, (12409/40000)⟩, ⟨38, true, (64959/500000)⟩, ⟨149, true, (87339/250000)⟩, ⟨145, true, (339389/1000000)⟩, ⟨138, true, (202929/500000)⟩, ⟨78, false, (619847/1000000)⟩, ⟨68, false, (83343/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [63, 47, 15, 89, 2, 81, 5], ⟨368, true, (69889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [61, 69, 17, 16, 91, 5, 77], ⟨456, true, (87003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [62, 70, 18, 17, 12, 76, 34], ⟨467, true, (134579/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [63, 71, 19, 18, 91, 6, 55], ⟨469, true, (22879/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [33, 69, 88, 18, 11, 62], ⟨78, false, (308509/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 70, 89, 19, 95, 3, 80], ⟨457, true, (158159/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [35, 71, 90, 20, 94, 2], ⟨479, true, (41293/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [42, 4, 86, 19, 8, 18, 28], ⟨16, true, (8973/40000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (8973/40000)⟩, ⟨479, true, (41293/250000)⟩, ⟨457, true, (158159/1000000)⟩, ⟨78, false, (308509/500000)⟩, ⟨469, true, (22879/100000)⟩, ⟨467, true, (134579/1000000)⟩, ⟨456, true, (87003/500000)⟩, ⟨368, true, (69889/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (8973/40000)⟩, ⟨479, true, (41293/250000)⟩, ⟨457, true, (158159/1000000)⟩, ⟨78, false, (308509/500000)⟩, ⟨469, true, (22879/100000)⟩, ⟨467, true, (134579/1000000)⟩, ⟨456, true, (87003/500000)⟩, ⟨368, true, (69889/500000)⟩, ⟨134, false, (660611/1000000)⟩, ⟨13, true, (12409/40000)⟩, ⟨145, true, (339389/1000000)⟩, ⟨69, true, (352911/1000000)⟩, ⟨15, true, (12409/40000)⟩, ⟨14, true, (440651/1000000)⟩, ⟨346, true, (127709/1000000)⟩, ⟨689, true, (181839/1000000)⟩, ⟨148, true, (32001/200000)⟩, ⟨39, true, (513797/1000000)⟩, ⟨169, false, (208409/500000)⟩, ⟨146, true, (7233/50000)⟩, ⟨139, true, (89211/250000)⟩, ⟨489, true, (55763/500000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 19, 20, 25, 30, 39, 52, 55, 56, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [23, 39, 41, 2, 13, 12], ⟨17, true, (64477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [24, 40, 42, 3, 25, 9], ⟨347, false, (513339/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [24, 35, 3, 43, 61, 11, 19], ⟨37, true, (338723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [25, 36, 4, 44, 43, 38, 18], ⟨678, true, (109773/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [22, 36, 37, 40, 14, 10, 46], ⟨457, true, (5189/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [23, 37, 38, 41, 21, 45, 26], ⟨478, true, (112083/1000000)⟩⟩, ⟨.polynomial 0, [3, 57, 50], ⟨39, true, (524723/1000000)⟩⟩, ⟨.polynomial 42, [63, 7, 26], ⟨14, true, (92397/200000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (92397/200000)⟩, ⟨39, true, (524723/1000000)⟩, ⟨478, true, (112083/1000000)⟩, ⟨457, true, (5189/31250)⟩, ⟨678, true, (109773/1000000)⟩, ⟨37, true, (338723/1000000)⟩, ⟨347, false, (513339/1000000)⟩, ⟨17, true, (64477/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [37, 64, 12], ⟨69, false, (509427/1000000)⟩⟩, ⟨.polynomial 43, [63, 8, 48], ⟨15, true, (157477/500000)⟩⟩, ⟨.polynomial 55, [24, 55, 14], ⟨349, true, (449499/1000000)⟩⟩, ⟨.polynomial 45, [57, 18, 7], ⟨378, true, (342551/1000000)⟩⟩, ⟨.polynomial 3, [7, 53, 51], ⟨145, true, (22003/62500)⟩⟩, ⟨.polynomial 4, [54, 14, 46], ⟨149, true, (87793/250000)⟩⟩, ⟨.polynomial 5, [73, 25, 7, 70, 43], ⟨36, true, (36311/200000)⟩⟩, ⟨.polynomial 56, [74, 31, 7, 63, 23], ⟨48, true, (135119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (135119/1000000)⟩, ⟨36, true, (36311/200000)⟩, ⟨149, true, (87793/250000)⟩, ⟨145, true, (22003/62500)⟩, ⟨378, true, (342551/1000000)⟩, ⟨349, true, (449499/1000000)⟩, ⟨15, true, (157477/500000)⟩, ⟨69, false, (509427/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [0, 58, 71, 59, 47], ⟨489, true, (447/4000)⟩⟩, ⟨.polynomial 10, [66, 60, 65, 4, 41], ⟨148, true, (32513/200000)⟩⟩, ⟨.polynomial 47, [10, 57, 8, 59, 41], ⟨17, true, (13343/100000)⟩⟩, ⟨.polynomial 14, [74, 51, 70, 23, 10], ⟨479, true, (84231/500000)⟩⟩, ⟨.polynomial 48, [71, 35, 70, 52, 11], ⟨789, true, (159891/1000000)⟩⟩, ⟨.polynomial 15, [55, 80, 66, 13, 41, 77, 50], ⟨136, true, (188733/1000000)⟩⟩, ⟨.polynomial 18, [57, 77, 62, 74, 4, 33, 47], ⟨146, true, (37599/250000)⟩⟩, ⟨.polynomial 49, [79, 11, 63, 20, 7, 69, 21], ⟨68, true, (147903/1000000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (147903/1000000)⟩, ⟨146, true, (37599/250000)⟩, ⟨136, true, (188733/1000000)⟩, ⟨789, true, (159891/1000000)⟩, ⟨479, true, (84231/500000)⟩, ⟨17, true, (13343/100000)⟩, ⟨148, true, (32513/200000)⟩, ⟨489, true, (447/4000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [56, 16, 75, 1, 35, 65, 46], ⟨67, true, (182249/1000000)⟩⟩, ⟨.polynomial 57, [11, 32, 45, 65, 14, 60, 33], ⟨689, true, (9391/50000)⟩⟩, ⟨.polynomial 50, [85, 22, 82, 14, 11, 20, 29], ⟨346, true, (136087/1000000)⟩⟩, ⟨.polynomial 30, [83, 27, 4], ⟨14, true, (467721/1000000)⟩⟩, ⟨.polynomial 51, [84, 3, 33], ⟨47, true, (102457/250000)⟩⟩, ⟨.polynomial 58, [58, 80, 9], ⟨47, false, (113951/200000)⟩⟩, ⟨.polynomial 31, [84, 11, 69], ⟨15, true, (31943/100000)⟩⟩, ⟨.polynomial 33, [6, 82, 63], ⟨69, true, (368249/1000000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (368249/1000000)⟩, ⟨15, true, (31943/100000)⟩, ⟨47, false, (113951/200000)⟩, ⟨47, true, (102457/250000)⟩, ⟨14, true, (467721/1000000)⟩, ⟨346, true, (136087/1000000)⟩, ⟨689, true, (9391/50000)⟩, ⟨67, true, (182249/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 52, [0, 57, 6], ⟨68, false, (312053/1000000)⟩⟩, ⟨.polynomial 53, [84, 58, 12], ⟨78, false, (615231/1000000)⟩⟩, ⟨.polynomial 59, [7, 12, 11], ⟨134, true, (29701/62500)⟩⟩, ⟨.polynomial 38, [76, 15, 68], ⟨149, true, (177231/500000)⟩⟩, ⟨.polynomial 54, [24, 2], ⟨38, true, (136541/1000000)⟩⟩, ⟨.polynomial 40, [6], ⟨13, true, (31943/100000)⟩⟩, ⟨.polynomial 41, [25], ⟨134, false, (40497/62500)⟩⟩, ⟨.polynomial 41, [4], ⟨145, false, (32799/62500)⟩⟩]
def state17 : List Endpoint := [⟨145, false, (32799/62500)⟩, ⟨134, false, (40497/62500)⟩, ⟨13, true, (31943/100000)⟩, ⟨38, true, (136541/1000000)⟩, ⟨149, true, (177231/500000)⟩, ⟨134, true, (29701/62500)⟩, ⟨78, false, (615231/1000000)⟩, ⟨68, false, (312053/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨145, false, (32799/62500)⟩, ⟨134, false, (40497/62500)⟩, ⟨13, true, (31943/100000)⟩, ⟨38, true, (136541/1000000)⟩, ⟨149, true, (177231/500000)⟩, ⟨134, true, (29701/62500)⟩, ⟨68, false, (312053/1000000)⟩, ⟨69, true, (368249/1000000)⟩, ⟨15, true, (31943/100000)⟩, ⟨47, false, (113951/200000)⟩, ⟨47, true, (102457/250000)⟩, ⟨14, true, (467721/1000000)⟩, ⟨346, true, (136087/1000000)⟩, ⟨689, true, (9391/50000)⟩, ⟨67, true, (182249/1000000)⟩, ⟨68, true, (147903/1000000)⟩, ⟨146, true, (37599/250000)⟩, ⟨17, true, (13343/100000)⟩, ⟨148, true, (32513/200000)⟩, ⟨489, true, (447/4000)⟩, ⟨145, true, (22003/62500)⟩, ⟨378, true, (342551/1000000)⟩, ⟨69, false, (509427/1000000)⟩, ⟨39, true, (524723/1000000)⟩, ⟨478, true, (112083/1000000)⟩, ⟨457, true, (5189/31250)⟩, ⟨347, false, (513339/1000000)⟩, ⟨16, true, (8973/40000)⟩, ⟨469, true, (22879/100000)⟩, ⟨467, true, (134579/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 27, 28, 31, 33, 34, 35, 38, 40, 44, 45, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [37, 16, 27, 61, 33, 30], ⟨169, false, (208141/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [10, 30, 15, 62, 4, 56, 22], ⟨368, true, (72009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [38, 30, 9, 63, 37, 2, 47], ⟨156, false, (493761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [37, 45, 18, 30, 65, 23, 53], ⟨456, true, (180801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [38, 46, 19, 31, 14, 52, 28], ⟨467, true, (3471/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [39, 47, 20, 32, 65, 9, 24], ⟨469, true, (23407/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [28, 45, 62, 20, 12, 38], ⟨78, false, (973/1600)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [29, 46, 63, 21, 67, 1], ⟨479, true, (84713/500000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (84713/500000)⟩, ⟨78, false, (973/1600)⟩, ⟨469, true, (23407/100000)⟩, ⟨467, true, (3471/25000)⟩, ⟨456, true, (180801/1000000)⟩, ⟨156, false, (493761/1000000)⟩, ⟨368, true, (72009/500000)⟩, ⟨169, false, (208141/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 3, 61, 20, 10, 19, 25], ⟨16, true, (122149/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [9, 55, 57, 34, 20, 17], ⟨17, true, (27899/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [10, 56, 58, 35, 41, 11], ⟨347, false, (50047/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [11, 57, 59, 36, 16, 65], ⟨137, true, (179259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [42, 52, 4, 60, 76, 14, 35], ⟨37, true, (86033/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 53, 5, 61, 60, 55, 26], ⟨678, true, (55451/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 53, 54, 57, 34, 10, 63], ⟨457, true, (21311/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [14, 54, 55, 58, 33, 62, 34], ⟨478, true, (11273/100000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (11273/100000)⟩, ⟨457, true, (21311/125000)⟩, ⟨678, true, (55451/500000)⟩, ⟨37, true, (86033/250000)⟩, ⟨137, true, (179259/1000000)⟩, ⟨347, false, (50047/100000)⟩, ⟨17, true, (27899/200000)⟩, ⟨16, true, (122149/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [3, 72, 67], ⟨39, true, (132533/250000)⟩⟩, ⟨.polynomial 42, [78, 8, 33], ⟨14, true, (243847/500000)⟩⟩, ⟨.polynomial 1, [79, 25, 12], ⟨49, true, (695319/1000000)⟩⟩, ⟨.polynomial 1, [55, 80, 13], ⟨69, false, (504147/1000000)⟩⟩, ⟨.polynomial 43, [79, 10, 66], ⟨15, true, (65099/200000)⟩⟩, ⟨.polynomial 55, [33, 73, 15], ⟨349, true, (463157/1000000)⟩⟩, ⟨.polynomial 60, [10, 73, 62], ⟨139, true, (365259/1000000)⟩⟩, ⟨.polynomial 45, [76, 21, 9], ⟨378, true, (4349/12500)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (4349/12500)⟩, ⟨139, true, (365259/1000000)⟩, ⟨349, true, (463157/1000000)⟩, ⟨15, true, (65099/200000)⟩, ⟨69, false, (504147/1000000)⟩, ⟨49, true, (695319/1000000)⟩, ⟨14, true, (243847/500000)⟩, ⟨39, true, (132533/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [9, 72, 70], ⟨145, true, (44561/125000)⟩⟩, ⟨.polynomial 4, [73, 17, 65], ⟨149, true, (177713/500000)⟩⟩, ⟨.polynomial 5, [90, 33, 9, 87, 62], ⟨36, true, (3/16)⟩⟩, ⟨.polynomial 56, [91, 45, 9, 82, 28], ⟨48, true, (2228/15625)⟩⟩, ⟨.polynomial 8, [0, 77, 9, 78, 66], ⟨489, true, (22587/200000)⟩⟩, ⟨.polynomial 10, [34, 79, 84, 4, 60], ⟨148, true, (41703/250000)⟩⟩, ⟨.polynomial 47, [12, 76, 9, 78, 30], ⟨17, true, (144109/1000000)⟩⟩, ⟨.polynomial 14, [12, 70, 87, 25, 11], ⟨479, true, (42861/250000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (42861/250000)⟩, ⟨17, true, (144109/1000000)⟩, ⟨148, true, (41703/250000)⟩, ⟨489, true, (22587/200000)⟩, ⟨48, true, (2228/15625)⟩, ⟨36, true, (3/16)⟩, ⟨149, true, (177713/500000)⟩, ⟨145, true, (44561/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (42861/250000)⟩, ⟨17, true, (144109/1000000)⟩, ⟨148, true, (41703/250000)⟩, ⟨489, true, (22587/200000)⟩, ⟨48, true, (2228/15625)⟩, ⟨36, true, (3/16)⟩, ⟨149, true, (177713/500000)⟩, ⟨145, true, (44561/125000)⟩, ⟨378, true, (4349/12500)⟩, ⟨139, true, (365259/1000000)⟩, ⟨349, true, (463157/1000000)⟩, ⟨69, false, (504147/1000000)⟩, ⟨49, true, (695319/1000000)⟩, ⟨14, true, (243847/500000)⟩, ⟨39, true, (132533/250000)⟩, ⟨478, true, (11273/100000)⟩, ⟨457, true, (21311/125000)⟩, ⟨678, true, (55451/500000)⟩, ⟨37, true, (86033/250000)⟩, ⟨347, false, (50047/100000)⟩, ⟨16, true, (122149/500000)⟩, ⟨78, false, (973/1600)⟩, ⟨469, true, (23407/100000)⟩, ⟨467, true, (3471/25000)⟩, ⟨156, false, (493761/1000000)⟩, ⟨368, true, (72009/500000)⟩, ⟨134, false, (40497/62500)⟩, ⟨69, true, (368249/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 29, 30, 33, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [39, 60, 50, 13, 9, 58, 34], ⟨136, true, (192551/1000000)⟩⟩, ⟨.polynomial 18, [41, 13, 46, 56, 3, 28, 31], ⟨146, true, (155211/1000000)⟩⟩, ⟨.polynomial 49, [60, 10, 47, 20, 6, 53, 21], ⟨68, true, (155097/1000000)⟩⟩, ⟨.polynomial 20, [40, 16, 57, 1, 30, 49, 31], ⟨67, true, (47727/250000)⟩⟩, ⟨.polynomial 57, [10, 29, 13, 49, 14, 44, 30], ⟨689, true, (197901/1000000)⟩⟩, ⟨.polynomial 50, [65, 22, 63, 13, 10, 20, 26], ⟨346, true, (140731/1000000)⟩⟩, ⟨.polynomial 30, [64, 26, 4], ⟨14, true, (492509/1000000)⟩⟩, ⟨.polynomial 51, [65, 3, 30], ⟨47, true, (105687/250000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (105687/250000)⟩, ⟨14, true, (492509/1000000)⟩, ⟨346, true, (140731/1000000)⟩, ⟨689, true, (197901/1000000)⟩, ⟨67, true, (47727/250000)⟩, ⟨68, true, (155097/1000000)⟩, ⟨146, true, (155211/1000000)⟩, ⟨136, true, (192551/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 58, [42, 62, 8], ⟨47, false, (566773/1000000)⟩⟩, ⟨.polynomial 31, [66, 10, 53], ⟨15, true, (330109/1000000)⟩⟩, ⟨.polynomial 33, [6, 64, 47], ⟨69, true, (94227/250000)⟩⟩, ⟨.polynomial 52, [0, 41, 6], ⟨68, false, (293313/1000000)⟩⟩, ⟨.polynomial 59, [6, 11, 10], ⟨134, true, (488493/1000000)⟩⟩, ⟨.polynomial 38, [59, 13, 51], ⟨149, true, (89361/250000)⟩⟩, ⟨.polynomial 54, [22, 35], ⟨38, true, (70549/500000)⟩⟩, ⟨.polynomial 61, [22, 39], ⟨456, true, (7377/40000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (7377/40000)⟩, ⟨38, true, (70549/500000)⟩, ⟨149, true, (89361/250000)⟩, ⟨134, true, (488493/1000000)⟩, ⟨68, false, (293313/1000000)⟩, ⟨69, true, (94227/250000)⟩, ⟨15, true, (330109/1000000)⟩, ⟨47, false, (566773/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [6], ⟨13, true, (330109/1000000)⟩⟩, ⟨.polynomial 41, [24], ⟨134, false, (80439/125000)⟩⟩, ⟨.polynomial 41, [5], ⟨145, false, (511507/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [54, 17, 39, 77, 50, 47], ⟨169, false, (415831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [11, 43, 16, 78, 5, 73, 28], ⟨368, true, (146611/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [55, 43, 10, 79, 54, 2, 64], ⟨156, false, (486849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [54, 62, 19, 42, 14, 68, 37], ⟨467, true, (28241/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [55, 63, 20, 43, 35, 9, 26], ⟨469, true, (238023/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (238023/1000000)⟩, ⟨467, true, (28241/200000)⟩, ⟨156, false, (486849/1000000)⟩, ⟨368, true, (146611/1000000)⟩, ⟨169, false, (415831/1000000)⟩, ⟨145, false, (511507/1000000)⟩, ⟨134, false, (80439/125000)⟩, ⟨13, true, (330109/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [35, 61, 78, 20, 12, 54], ⟨78, false, (120389/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [36, 62, 79, 21, 37, 1], ⟨479, true, (172173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 3, 77, 20, 9, 19, 27], ⟨16, true, (261329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [8, 71, 73, 43, 20, 17], ⟨17, true, (37391/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [9, 72, 74, 44, 57, 10], ⟨347, false, (493817/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [10, 73, 75, 45, 16, 81], ⟨137, true, (93163/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [58, 68, 4, 76, 90, 13, 44], ⟨37, true, (174527/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 69, 5, 77, 76, 71, 26], ⟨678, true, (22561/200000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (22561/200000)⟩, ⟨37, true, (174527/500000)⟩, ⟨137, true, (93163/500000)⟩, ⟨347, false, (493817/1000000)⟩, ⟨17, true, (37391/250000)⟩, ⟨16, true, (261329/1000000)⟩, ⟨479, true, (172173/1000000)⟩, ⟨78, false, (120389/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨678, true, (22561/200000)⟩, ⟨37, true, (174527/500000)⟩, ⟨137, true, (93163/500000)⟩, ⟨347, false, (493817/1000000)⟩, ⟨17, true, (37391/250000)⟩, ⟨16, true, (261329/1000000)⟩, ⟨479, true, (172173/1000000)⟩, ⟨78, false, (120389/200000)⟩, ⟨469, true, (238023/1000000)⟩, ⟨467, true, (28241/200000)⟩, ⟨156, false, (486849/1000000)⟩, ⟨368, true, (146611/1000000)⟩, ⟨169, false, (415831/1000000)⟩, ⟨145, false, (511507/1000000)⟩, ⟨134, false, (80439/125000)⟩, ⟨456, true, (7377/40000)⟩, ⟨134, true, (488493/1000000)⟩, ⟨69, true, (94227/250000)⟩, ⟨346, true, (140731/1000000)⟩, ⟨146, true, (155211/1000000)⟩, ⟨148, true, (41703/250000)⟩, ⟨489, true, (22587/200000)⟩, ⟨145, true, (44561/125000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 26, 30, 34, 35, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 32, 33, 36, 22, 15, 42], ⟨457, true, (1379/8000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [13, 33, 34, 37, 21, 41, 22], ⟨478, true, (56983/500000)⟩⟩, ⟨.polynomial 0, [3, 51, 46], ⟨39, true, (267527/500000)⟩⟩, ⟨.polynomial 42, [56, 8, 22], ⟨14, true, (25477/50000)⟩⟩, ⟨.polynomial 1, [57, 21, 12], ⟨49, true, (707931/1000000)⟩⟩, ⟨.polynomial 1, [34, 58, 13], ⟨69, false, (250097/500000)⟩⟩, ⟨.polynomial 43, [58, 10, 45], ⟨15, true, (83891/250000)⟩⟩, ⟨.polynomial 55, [25, 52, 15], ⟨349, true, (235877/500000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (235877/500000)⟩, ⟨15, true, (83891/250000)⟩, ⟨69, false, (250097/500000)⟩, ⟨49, true, (707931/1000000)⟩, ⟨14, true, (25477/50000)⟩, ⟨39, true, (267527/500000)⟩, ⟨478, true, (56983/500000)⟩, ⟨457, true, (1379/8000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [10, 52, 41], ⟨139, true, (186163/500000)⟩⟩, ⟨.polynomial 45, [55, 20, 9], ⟨378, true, (11013/31250)⟩⟩, ⟨.polynomial 3, [9, 51, 49], ⟨145, true, (2867/8000)⟩⟩, ⟨.polynomial 4, [52, 17, 44], ⟨149, true, (358173/1000000)⟩⟩, ⟨.polynomial 5, [67, 29, 9, 65, 41], ⟨36, true, (38213/200000)⟩⟩, ⟨.polynomial 56, [68, 33, 9, 61, 27], ⟨48, true, (74321/500000)⟩⟩, ⟨.polynomial 8, [0, 56, 9, 57, 45], ⟨489, true, (115451/1000000)⟩⟩, ⟨.polynomial 10, [31, 58, 63, 4, 39], ⟨148, true, (169853/1000000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (169853/1000000)⟩, ⟨489, true, (115451/1000000)⟩, ⟨48, true, (74321/500000)⟩, ⟨36, true, (38213/200000)⟩, ⟨149, true, (358173/1000000)⟩, ⟨145, true, (2867/8000)⟩, ⟨378, true, (11013/31250)⟩, ⟨139, true, (186163/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [12, 55, 9, 57, 29], ⟨17, true, (153653/1000000)⟩⟩, ⟨.polynomial 14, [12, 49, 66, 25, 11], ⟨479, true, (175879/1000000)⟩⟩, ⟨.polynomial 15, [52, 73, 63, 14, 9, 71, 47], ⟨136, true, (97893/500000)⟩⟩, ⟨.polynomial 18, [54, 14, 59, 69, 3, 36, 44], ⟨146, true, (79773/500000)⟩⟩, ⟨.polynomial 49, [73, 10, 60, 21, 6, 66, 23], ⟨68, true, (1601/10000)⟩⟩, ⟨.polynomial 20, [53, 17, 70, 1, 38, 62, 44], ⟨67, true, (98743/500000)⟩⟩, ⟨.polynomial 57, [10, 33, 13, 62, 14, 57, 36], ⟨689, true, (50897/250000)⟩⟩, ⟨.polynomial 50, [78, 23, 76, 13, 10, 21, 30], ⟨346, true, (28969/200000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (28969/200000)⟩, ⟨689, true, (50897/250000)⟩, ⟨67, true, (98743/500000)⟩, ⟨68, true, (1601/10000)⟩, ⟨146, true, (79773/500000)⟩, ⟨136, true, (97893/500000)⟩, ⟨479, true, (175879/1000000)⟩, ⟨17, true, (153653/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [77, 29, 4], ⟨14, true, (4111/8000)⟩⟩, ⟨.polynomial 51, [78, 3, 34], ⟨47, true, (431691/1000000)⟩⟩, ⟨.polynomial 58, [55, 75, 8], ⟨47, false, (281169/500000)⟩⟩, ⟨.polynomial 31, [79, 10, 66], ⟨15, true, (339653/1000000)⟩⟩, ⟨.polynomial 33, [6, 77, 60], ⟨69, true, (191743/500000)⟩⟩, ⟨.polynomial 52, [0, 54, 6], ⟨68, false, (35131/125000)⟩⟩, ⟨.polynomial 52, [9, 1, 7], ⟨89, true, (373587/500000)⟩⟩, ⟨.polynomial 59, [7, 12, 11], ⟨134, true, (500177/1000000)⟩⟩]
def state29 : List Endpoint := [⟨134, true, (500177/1000000)⟩, ⟨89, true, (373587/500000)⟩, ⟨68, false, (35131/125000)⟩, ⟨69, true, (191743/500000)⟩, ⟨15, true, (339653/1000000)⟩, ⟨47, false, (281169/500000)⟩, ⟨47, true, (431691/1000000)⟩, ⟨14, true, (4111/8000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [73, 14, 65], ⟨149, true, (361879/1000000)⟩⟩, ⟨.polynomial 54, [23, 40], ⟨38, true, (2901/20000)⟩⟩, ⟨.polynomial 61, [23, 44], ⟨456, true, (187823/1000000)⟩⟩, ⟨.polynomial 40, [7], ⟨13, true, (339653/1000000)⟩⟩, ⟨.polynomial 41, [25], ⟨134, false, (5133/8000)⟩⟩, ⟨.polynomial 41, [5], ⟨145, false, (499823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [68, 18, 43, 91, 64, 61], ⟨169, false, (207713/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [12, 48, 17, 92, 5, 87, 29], ⟨368, true, (37243/250000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (37243/250000)⟩, ⟨169, false, (207713/500000)⟩, ⟨145, false, (499823/1000000)⟩, ⟨134, false, (5133/8000)⟩, ⟨13, true, (339653/1000000)⟩, ⟨456, true, (187823/1000000)⟩, ⟨38, true, (2901/20000)⟩, ⟨149, true, (361879/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨368, true, (37243/250000)⟩, ⟨169, false, (207713/500000)⟩, ⟨145, false, (499823/1000000)⟩, ⟨134, false, (5133/8000)⟩, ⟨13, true, (339653/1000000)⟩, ⟨456, true, (187823/1000000)⟩, ⟨149, true, (361879/1000000)⟩, ⟨134, true, (500177/1000000)⟩, ⟨89, true, (373587/500000)⟩, ⟨68, false, (35131/125000)⟩, ⟨69, true, (191743/500000)⟩, ⟨15, true, (339653/1000000)⟩, ⟨47, true, (431691/1000000)⟩, ⟨14, true, (4111/8000)⟩, ⟨346, true, (28969/200000)⟩, ⟨689, true, (50897/250000)⟩, ⟨67, true, (98743/500000)⟩, ⟨68, true, (1601/10000)⟩, ⟨146, true, (79773/500000)⟩, ⟨17, true, (153653/1000000)⟩, ⟨148, true, (169853/1000000)⟩, ⟨489, true, (115451/1000000)⟩, ⟨145, true, (2867/8000)⟩, ⟨69, false, (250097/500000)⟩, ⟨49, true, (707931/1000000)⟩, ⟨39, true, (267527/500000)⟩, ⟨478, true, (56983/500000)⟩, ⟨457, true, (1379/8000)⟩, ⟨347, false, (493817/1000000)⟩, ⟨16, true, (261329/1000000)⟩, ⟨469, true, (238023/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 29, 34, 35, 37, 38, 39, 43, 45, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [37, 30, 10, 61, 36, 2, 46], ⟨156, false, (120169/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [36, 44, 18, 30, 13, 50, 27], ⟨467, true, (14323/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [37, 45, 19, 31, 26, 8, 23], ⟨469, true, (243893/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [26, 43, 60, 19, 12, 36], ⟨78, false, (597561/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [27, 44, 61, 20, 28, 1], ⟨479, true, (17697/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [33, 3, 59, 19, 9, 18, 24], ⟨16, true, (275441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [8, 53, 55, 33, 19, 17], ⟨17, true, (39703/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [9, 54, 56, 34, 39, 10], ⟨347, false, (122283/250000)⟩⟩]
def state31 : List Endpoint := [⟨347, false, (122283/250000)⟩, ⟨17, true, (39703/250000)⟩, ⟨16, true, (275441/1000000)⟩, ⟨479, true, (17697/100000)⟩, ⟨78, false, (597561/1000000)⟩, ⟨469, true, (243893/1000000)⟩, ⟨467, true, (14323/100000)⟩, ⟨156, false, (120169/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [10, 55, 57, 35, 15, 63], ⟨137, true, (38571/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [40, 50, 4, 58, 72, 13, 34], ⟨37, true, (353809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 51, 5, 59, 58, 53, 25], ⟨678, true, (113879/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 51, 52, 55, 33, 16, 61], ⟨457, true, (43409/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [13, 52, 53, 56, 32, 60, 33], ⟨478, true, (11523/100000)⟩⟩, ⟨.polynomial 0, [3, 70, 65], ⟨39, true, (539809/1000000)⟩⟩, ⟨.polynomial 42, [75, 8, 32], ⟨14, true, (527987/1000000)⟩⟩, ⟨.polynomial 1, [76, 25, 12], ⟨49, true, (720379/1000000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (720379/1000000)⟩, ⟨14, true, (527987/1000000)⟩, ⟨39, true, (539809/1000000)⟩, ⟨478, true, (11523/100000)⟩, ⟨457, true, (43409/250000)⟩, ⟨678, true, (113879/1000000)⟩, ⟨37, true, (353809/1000000)⟩, ⟨137, true, (38571/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 1, [53, 77, 13], ⟨69, false, (123581/250000)⟩⟩, ⟨.polynomial 43, [77, 10, 64], ⟨15, true, (86203/250000)⟩⟩, ⟨.polynomial 55, [32, 71, 15], ⟨349, true, (240869/500000)⟩⟩, ⟨.polynomial 60, [10, 71, 60], ⟨139, true, (75771/200000)⟩⟩, ⟨.polynomial 45, [74, 20, 9], ⟨378, true, (355851/1000000)⟩⟩, ⟨.polynomial 3, [9, 70, 68], ⟨145, true, (89909/250000)⟩⟩, ⟨.polynomial 4, [71, 17, 63], ⟨149, true, (36297/100000)⟩⟩, ⟨.polynomial 5, [86, 33, 9, 84, 60], ⟨36, true, (96943/500000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (96943/500000)⟩, ⟨149, true, (36297/100000)⟩, ⟨145, true, (89909/250000)⟩, ⟨378, true, (355851/1000000)⟩, ⟨139, true, (75771/200000)⟩, ⟨349, true, (240869/500000)⟩, ⟨15, true, (86203/250000)⟩, ⟨69, false, (123581/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [87, 44, 9, 80, 27], ⟨48, true, (49/320)⟩⟩, ⟨.polynomial 8, [0, 75, 9, 76, 64], ⟨489, true, (117733/1000000)⟩⟩, ⟨.polynomial 10, [33, 77, 82, 4, 58], ⟨148, true, (3449/20000)⟩⟩, ⟨.polynomial 47, [12, 74, 9, 76, 29], ⟨17, true, (81199/500000)⟩⟩, ⟨.polynomial 14, [12, 68, 85, 25, 11], ⟨479, true, (90707/500000)⟩⟩, ⟨.polynomial 48, [86, 44, 37, 69, 12], ⟨789, true, (22359/125000)⟩⟩, ⟨.polynomial 15, [72, 93, 83, 15, 10, 91, 67], ⟨136, true, (9929/50000)⟩⟩, ⟨.polynomial 18, [74, 15, 79, 89, 4, 41, 64], ⟨146, true, (81657/500000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (81657/500000)⟩, ⟨136, true, (9929/50000)⟩, ⟨789, true, (22359/125000)⟩, ⟨479, true, (90707/500000)⟩, ⟨17, true, (81199/500000)⟩, ⟨148, true, (3449/20000)⟩, ⟨489, true, (117733/1000000)⟩, ⟨48, true, (49/320)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, true, (81657/500000)⟩, ⟨136, true, (9929/50000)⟩, ⟨789, true, (22359/125000)⟩, ⟨479, true, (90707/500000)⟩, ⟨17, true, (81199/500000)⟩, ⟨148, true, (3449/20000)⟩, ⟨489, true, (117733/1000000)⟩, ⟨48, true, (49/320)⟩, ⟨36, true, (96943/500000)⟩, ⟨149, true, (36297/100000)⟩, ⟨145, true, (89909/250000)⟩, ⟨378, true, (355851/1000000)⟩, ⟨139, true, (75771/200000)⟩, ⟨349, true, (240869/500000)⟩, ⟨69, false, (123581/250000)⟩, ⟨49, true, (720379/1000000)⟩, ⟨14, true, (527987/1000000)⟩, ⟨39, true, (539809/1000000)⟩, ⟨478, true, (11523/100000)⟩, ⟨457, true, (43409/250000)⟩, ⟨678, true, (113879/1000000)⟩, ⟨37, true, (353809/1000000)⟩, ⟨347, false, (122283/250000)⟩, ⟨16, true, (275441/1000000)⟩, ⟨78, false, (597561/1000000)⟩, ⟨469, true, (243893/1000000)⟩, ⟨467, true, (14323/100000)⟩, ⟨156, false, (120169/250000)⟩, ⟨368, true, (37243/250000)⟩, ⟨134, false, (5133/8000)⟩, ⟨69, true, (191743/500000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 30, 31, 32, 35, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [61, 11, 48, 21, 7, 54, 22], ⟨68, true, (164043/1000000)⟩⟩, ⟨.polynomial 20, [41, 17, 58, 1, 31, 50, 32], ⟨67, true, (101461/500000)⟩⟩, ⟨.polynomial 21, [9, 44, 8, 25, 17, 45, 35], ⟨146, true, (163739/1000000)⟩⟩, ⟨.polynomial 57, [12, 31, 15, 51, 16, 46, 32], ⟨689, true, (52253/250000)⟩⟩, ⟨.polynomial 50, [67, 24, 65, 15, 12, 22, 28], ⟨346, true, (147911/1000000)⟩⟩, ⟨.polynomial 30, [66, 28, 2], ⟨14, true, (26609/50000)⟩⟩, ⟨.polynomial 51, [67, 4, 32], ⟨47, true, (27447/62500)⟩⟩, ⟨.polynomial 58, [44, 64, 10], ⟨47, false, (556803/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, false, (556803/1000000)⟩, ⟨47, true, (27447/62500)⟩, ⟨14, true, (26609/50000)⟩, ⟨346, true, (147911/1000000)⟩, ⟨689, true, (52253/250000)⟩, ⟨146, true, (163739/1000000)⟩, ⟨67, true, (101461/500000)⟩, ⟨68, true, (164043/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [68, 12, 55], ⟨15, true, (174199/500000)⟩⟩, ⟨.polynomial 33, [7, 66, 49], ⟨69, true, (194461/500000)⟩⟩, ⟨.polynomial 52, [0, 43, 6], ⟨68, false, (67547/250000)⟩⟩, ⟨.polynomial 52, [10, 1, 7], ⟨89, true, (761977/1000000)⟩⟩, ⟨.polynomial 53, [69, 45, 14], ⟨78, false, (477/800)⟩⟩, ⟨.polynomial 59, [8, 14, 10], ⟨134, true, (51023/100000)⟩⟩, ⟨.polynomial 38, [63, 17, 55], ⟨149, true, (183707/500000)⟩⟩, ⟨.polynomial 54, [26, 2], ⟨38, true, (29689/200000)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (29689/200000)⟩, ⟨149, true, (183707/500000)⟩, ⟨134, true, (51023/100000)⟩, ⟨78, false, (477/800)⟩, ⟨89, true, (761977/1000000)⟩, ⟨68, false, (67547/250000)⟩, ⟨69, true, (194461/500000)⟩, ⟨15, true, (174199/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [26, 43], ⟨456, true, (95327/500000)⟩⟩, ⟨.polynomial 40, [8], ⟨13, true, (174199/500000)⟩⟩, ⟨.polynomial 41, [28], ⟨134, false, (160091/250000)⟩⟩, ⟨.polynomial 41, [5], ⟨145, false, (48977/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [58, 17, 43, 81, 54, 51], ⟨169, false, (207517/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [13, 47, 19, 82, 5, 77, 32], ⟨368, true, (30233/200000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [14, 48, 20, 83, 81, 72, 67], ⟨569, true, (28169/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 5,1, true⟩, [60, 48, 13, 84, 59, 3, 69], ⟨156, false, (1901/4000)⟩⟩]
def state37 : List Endpoint := [⟨156, false, (1901/4000)⟩, ⟨569, true, (28169/200000)⟩, ⟨368, true, (30233/200000)⟩, ⟨169, false, (207517/500000)⟩, ⟨145, false, (48977/100000)⟩, ⟨134, false, (160091/250000)⟩, ⟨13, true, (174199/500000)⟩, ⟨456, true, (95327/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [59, 67, 23, 47, 17, 73, 42], ⟨467, true, (145047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [60, 68, 24, 48, 40, 10, 31], ⟨469, true, (7797/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [40, 66, 83, 24, 15, 59], ⟨78, false, (118461/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [41, 67, 84, 25, 42, 1], ⟨479, true, (182469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [1, 48, 27, 26, 43, 0, 34], ⟨469, true, (251529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [51, 4, 83, 24, 11, 23, 33], ⟨16, true, (143931/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [10, 77, 79, 49, 24, 21], ⟨17, true, (20901/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [11, 78, 80, 50, 63, 12], ⟨347, false, (24261/50000)⟩⟩]
def state38 : List Endpoint := [⟨347, false, (24261/50000)⟩, ⟨17, true, (20901/125000)⟩, ⟨16, true, (143931/500000)⟩, ⟨469, true, (251529/1000000)⟩, ⟨479, true, (182469/1000000)⟩, ⟨78, false, (118461/200000)⟩, ⟨469, true, (7797/31250)⟩, ⟨467, true, (145047/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨347, false, (24261/50000)⟩, ⟨17, true, (20901/125000)⟩, ⟨16, true, (143931/500000)⟩, ⟨469, true, (251529/1000000)⟩, ⟨479, true, (182469/1000000)⟩, ⟨78, false, (118461/200000)⟩, ⟨467, true, (145047/1000000)⟩, ⟨156, false, (1901/4000)⟩, ⟨569, true, (28169/200000)⟩, ⟨368, true, (30233/200000)⟩, ⟨169, false, (207517/500000)⟩, ⟨145, false, (48977/100000)⟩, ⟨134, false, (160091/250000)⟩, ⟨13, true, (174199/500000)⟩, ⟨456, true, (95327/500000)⟩, ⟨134, true, (51023/100000)⟩, ⟨89, true, (761977/1000000)⟩, ⟨69, true, (194461/500000)⟩, ⟨346, true, (147911/1000000)⟩, ⟨689, true, (52253/250000)⟩, ⟨146, true, (163739/1000000)⟩, ⟨148, true, (3449/20000)⟩, ⟨489, true, (117733/1000000)⟩, ⟨145, true, (89909/250000)⟩, ⟨39, true, (539809/1000000)⟩, ⟨457, true, (43409/250000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 22, 27, 28, 29, 37, 38, 42, 49, 51, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [11, 41, 43, 25, 15, 49], ⟨137, true, (198723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [27, 36, 5, 44, 58, 14, 25], ⟨37, true, (89627/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [28, 37, 6, 45, 44, 39, 21], ⟨678, true, (114903/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 37, 38, 41, 26, 17, 47], ⟨457, true, (174629/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [14, 38, 39, 42, 25, 46, 26], ⟨478, true, (23269/200000)⟩⟩, ⟨.polynomial 0, [3, 56, 51], ⟨39, true, (136127/250000)⟩⟩, ⟨.polynomial 42, [61, 8, 26], ⟨14, true, (544601/1000000)⟩⟩, ⟨.polynomial 1, [62, 24, 10], ⟨49, true, (733451/1000000)⟩⟩]
def state39 : List Endpoint := [⟨49, true, (733451/1000000)⟩, ⟨14, true, (544601/1000000)⟩, ⟨39, true, (136127/250000)⟩, ⟨478, true, (23269/200000)⟩, ⟨457, true, (174629/1000000)⟩, ⟨678, true, (114903/1000000)⟩, ⟨37, true, (89627/250000)⟩, ⟨137, true, (198723/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 1, [39, 63, 11], ⟨69, false, (15209/31250)⟩⟩, ⟨.polynomial 43, [63, 10, 50], ⟨15, true, (44151/125000)⟩⟩, ⟨.polynomial 55, [28, 57, 13], ⟨349, true, (12311/25000)⟩⟩, ⟨.polynomial 60, [10, 57, 46], ⟨139, true, (384723/1000000)⟩⟩, ⟨.polynomial 45, [60, 21, 9], ⟨378, true, (89767/250000)⟩⟩, ⟨.polynomial 3, [9, 56, 54], ⟨145, true, (360629/1000000)⟩⟩, ⟨.polynomial 4, [57, 18, 49], ⟨149, true, (368469/1000000)⟩⟩, ⟨.polynomial 5, [72, 32, 9, 70, 46], ⟨36, true, (12269/62500)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (12269/62500)⟩, ⟨149, true, (368469/1000000)⟩, ⟨145, true, (360629/1000000)⟩, ⟨378, true, (89767/250000)⟩, ⟨139, true, (384723/1000000)⟩, ⟨349, true, (12311/25000)⟩, ⟨15, true, (44151/125000)⟩, ⟨69, false, (15209/31250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [73, 37, 9, 66, 28], ⟨48, true, (39253/250000)⟩⟩, ⟨.polynomial 8, [0, 61, 9, 62, 50], ⟨489, true, (60009/500000)⟩⟩, ⟨.polynomial 10, [33, 63, 68, 4, 45], ⟨148, true, (34933/200000)⟩⟩, ⟨.polynomial 47, [12, 60, 9, 62, 30], ⟨17, true, (2131/12500)⟩⟩, ⟨.polynomial 14, [12, 54, 71, 23, 11], ⟨479, true, (188217/1000000)⟩⟩, ⟨.polynomial 48, [72, 40, 37, 55, 12], ⟨789, true, (185543/1000000)⟩⟩, ⟨.polynomial 15, [58, 79, 69, 15, 10, 77, 53], ⟨136, true, (25137/125000)⟩⟩, ⟨.polynomial 18, [60, 15, 65, 75, 4, 40, 51], ⟨146, true, (83393/500000)⟩⟩]
def state41 : List Endpoint := [⟨146, true, (83393/500000)⟩, ⟨136, true, (25137/125000)⟩, ⟨789, true, (185543/1000000)⟩, ⟨479, true, (188217/1000000)⟩, ⟨17, true, (2131/12500)⟩, ⟨148, true, (34933/200000)⟩, ⟨489, true, (60009/500000)⟩, ⟨48, true, (39253/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [79, 11, 66, 22, 7, 72, 24], ⟨68, true, (41907/250000)⟩⟩, ⟨.polynomial 20, [59, 18, 76, 1, 42, 68, 51], ⟨67, true, (207741/1000000)⟩⟩, ⟨.polynomial 62, [60, 12, 65, 2, 34, 69, 52], ⟨567, true, (126169/1000000)⟩⟩, ⟨.polynomial 21, [10, 63, 9, 29, 19, 64, 55], ⟨146, true, (168831/1000000)⟩⟩, ⟨.polynomial 57, [13, 37, 16, 70, 17, 65, 40], ⟨689, true, (214371/1000000)⟩⟩, ⟨.polynomial 50, [86, 26, 84, 16, 13, 24, 34], ⟨346, true, (37767/250000)⟩⟩, ⟨.polynomial 30, [85, 32, 2], ⟨14, true, (549693/1000000)⟩⟩, ⟨.polynomial 51, [86, 5, 37], ⟨47, true, (111447/250000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (111447/250000)⟩, ⟨14, true, (549693/1000000)⟩, ⟨346, true, (37767/250000)⟩, ⟨689, true, (214371/1000000)⟩, ⟨146, true, (168831/1000000)⟩, ⟨567, true, (126169/1000000)⟩, ⟨67, true, (207741/1000000)⟩, ⟨68, true, (41907/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨47, true, (111447/250000)⟩, ⟨14, true, (549693/1000000)⟩, ⟨346, true, (37767/250000)⟩, ⟨689, true, (214371/1000000)⟩, ⟨146, true, (168831/1000000)⟩, ⟨567, true, (126169/1000000)⟩, ⟨67, true, (207741/1000000)⟩, ⟨68, true, (41907/250000)⟩, ⟨136, true, (25137/125000)⟩, ⟨789, true, (185543/1000000)⟩, ⟨479, true, (188217/1000000)⟩, ⟨17, true, (2131/12500)⟩, ⟨148, true, (34933/200000)⟩, ⟨489, true, (60009/500000)⟩, ⟨145, true, (360629/1000000)⟩, ⟨378, true, (89767/250000)⟩, ⟨49, true, (733451/1000000)⟩, ⟨39, true, (136127/250000)⟩, ⟨478, true, (23269/200000)⟩, ⟨457, true, (174629/1000000)⟩, ⟨678, true, (114903/1000000)⟩, ⟨347, false, (24261/50000)⟩, ⟨16, true, (143931/500000)⟩, ⟨467, true, (145047/1000000)⟩, ⟨156, false, (1901/4000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 19, 24, 26, 27, 28, 29, 32, 34, 38, 39, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [30, 49, 10], ⟨47, false, (11/20)⟩⟩, ⟨.polynomial 31, [53, 12, 40], ⟨15, true, (1114/3125)⟩⟩, ⟨.polynomial 33, [8, 51, 35], ⟨69, true, (393741/1000000)⟩⟩, ⟨.polynomial 52, [0, 30, 6], ⟨68, false, (26001/100000)⟩⟩, ⟨.polynomial 52, [11, 1, 7], ⟨89, true, (38787/50000)⟩⟩, ⟨.polynomial 52, [12, 32, 8], ⟨69, false, (486123/1000000)⟩⟩, ⟨.polynomial 53, [55, 33, 15], ⟨78, false, (589579/1000000)⟩⟩, ⟨.polynomial 59, [9, 15, 11], ⟨134, true, (104199/200000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (104199/200000)⟩, ⟨78, false, (589579/1000000)⟩, ⟨69, false, (486123/1000000)⟩, ⟨89, true, (38787/50000)⟩, ⟨68, false, (26001/100000)⟩, ⟨69, true, (393741/1000000)⟩, ⟨15, true, (1114/3125)⟩, ⟨47, false, (11/20)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [49, 18, 42], ⟨149, true, (374217/1000000)⟩⟩, ⟨.polynomial 63, [48, 14, 45], ⟨156, true, (312169/1000000)⟩⟩, ⟨.polynomial 54, [25, 3], ⟨38, true, (2377/15625)⟩⟩, ⟨.polynomial 61, [25, 35], ⟨456, true, (193093/1000000)⟩⟩, ⟨.polynomial 40, [10], ⟨13, true, (1114/3125)⟩⟩, ⟨.polynomial 41, [27], ⟨134, false, (639371/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨145, false, (95801/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [46, 19, 37, 68, 43, 40], ⟨169, false, (414557/1000000)⟩⟩]
def state44 : List Endpoint := [⟨169, false, (414557/1000000)⟩, ⟨145, false, (95801/200000)⟩, ⟨134, false, (639371/1000000)⟩, ⟨13, true, (1114/3125)⟩, ⟨456, true, (193093/1000000)⟩, ⟨38, true, (2377/15625)⟩, ⟨156, true, (312169/1000000)⟩, ⟨149, true, (374217/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [15, 39, 22, 69, 5, 64, 31], ⟨368, true, (153583/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [16, 40, 23, 70, 68, 59, 54], ⟨569, true, (35513/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [47, 53, 25, 40, 18, 59, 36], ⟨467, true, (146697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [48, 54, 26, 41, 35, 10, 32], ⟨469, true, (255397/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [14, 53, 69, 26, 16, 47], ⟨78, false, (73213/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [15, 54, 70, 27, 37, 1], ⟨479, true, (23647/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [1, 42, 29, 28, 38, 0, 35], ⟨469, true, (260153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 4, 69, 25, 10, 24, 34], ⟨16, true, (59879/200000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (59879/200000)⟩, ⟨469, true, (260153/1000000)⟩, ⟨479, true, (23647/125000)⟩, ⟨78, false, (73213/125000)⟩, ⟨469, true, (255397/1000000)⟩, ⟨467, true, (146697/1000000)⟩, ⟨569, true, (35513/250000)⟩, ⟨368, true, (153583/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [9, 63, 65, 43, 25, 22], ⟨17, true, (35187/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [10, 64, 66, 44, 51, 11], ⟨347, false, (240563/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [11, 65, 67, 45, 18, 73], ⟨137, true, (205279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [12, 66, 68, 46, 31, 17], ⟨167, true, (93387/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [53, 62, 6, 69, 83, 15, 45], ⟨37, true, (363303/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [54, 63, 7, 70, 69, 64, 32], ⟨678, true, (23183/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [14, 63, 64, 2, 44, 18, 72], ⟨457, true, (175493/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [15, 64, 65, 3, 43, 71, 44], ⟨478, true, (58703/500000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (58703/500000)⟩, ⟨457, true, (175493/1000000)⟩, ⟨678, true, (23183/200000)⟩, ⟨37, true, (363303/1000000)⟩, ⟨167, true, (93387/1000000)⟩, ⟨137, true, (205279/1000000)⟩, ⟨347, false, (240563/500000)⟩, ⟨17, true, (35187/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨478, true, (58703/500000)⟩, ⟨457, true, (175493/1000000)⟩, ⟨678, true, (23183/200000)⟩, ⟨37, true, (363303/1000000)⟩, ⟨167, true, (93387/1000000)⟩, ⟨137, true, (205279/1000000)⟩, ⟨347, false, (240563/500000)⟩, ⟨17, true, (35187/200000)⟩, ⟨16, true, (59879/200000)⟩, ⟨469, true, (260153/1000000)⟩, ⟨479, true, (23647/125000)⟩, ⟨78, false, (73213/125000)⟩, ⟨569, true, (35513/250000)⟩, ⟨368, true, (153583/1000000)⟩, ⟨169, false, (414557/1000000)⟩, ⟨145, false, (95801/200000)⟩, ⟨134, false, (639371/1000000)⟩, ⟨13, true, (1114/3125)⟩, ⟨134, true, (104199/200000)⟩, ⟨89, true, (38787/50000)⟩, ⟨69, true, (393741/1000000)⟩, ⟨346, true, (37767/250000)⟩, ⟨146, true, (168831/1000000)⟩, ⟨567, true, (126169/1000000)⟩, ⟨67, true, (207741/1000000)⟩, ⟨68, true, (41907/250000)⟩, ⟨148, true, (34933/200000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 24, 27, 29, 34, 36, 37, 38, 39, 44, 57, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [3, 48, 43], ⟨39, true, (549303/1000000)⟩⟩, ⟨.polynomial 42, [53, 9, 23], ⟨14, true, (280613/500000)⟩⟩, ⟨.polynomial 1, [54, 22, 11], ⟨49, true, (373447/500000)⟩⟩, ⟨.polynomial 1, [34, 55, 12], ⟨69, false, (29879/62500)⟩⟩, ⟨.polynomial 43, [55, 11, 42], ⟨15, true, (72387/200000)⟩⟩, ⟨.polynomial 64, [1, 53, 38], ⟨67, false, (9127/31250)⟩⟩, ⟨.polynomial 65, [30, 31, 8], ⟨78, true, (122821/250000)⟩⟩, ⟨.polynomial 55, [28, 51, 16], ⟨349, true, (504221/1000000)⟩⟩]
def state47 : List Endpoint := [⟨349, true, (504221/1000000)⟩, ⟨78, true, (122821/250000)⟩, ⟨67, false, (9127/31250)⟩, ⟨15, true, (72387/200000)⟩, ⟨69, false, (29879/62500)⟩, ⟨49, true, (373447/500000)⟩, ⟨14, true, (280613/500000)⟩, ⟨39, true, (549303/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [13, 51, 42], ⟨139, true, (391279/1000000)⟩⟩, ⟨.polynomial 45, [54, 22, 11], ⟨378, true, (181249/500000)⟩⟩, ⟨.polynomial 3, [11, 50, 48], ⟨145, true, (361493/1000000)⟩⟩, ⟨.polynomial 4, [51, 21, 45], ⟨149, true, (46897/125000)⟩⟩, ⟨.polynomial 66, [50, 35, 16], ⟨156, true, (78139/250000)⟩⟩, ⟨.polynomial 67, [17, 47, 46], ⟨169, true, (279387/1000000)⟩⟩, ⟨.polynomial 5, [68, 34, 13, 66, 45], ⟨36, true, (99259/500000)⟩⟩, ⟨.polynomial 56, [69, 41, 13, 62, 31], ⟨48, true, (160677/1000000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (160677/1000000)⟩, ⟨36, true, (99259/500000)⟩, ⟨169, true, (279387/1000000)⟩, ⟨156, true, (78139/250000)⟩, ⟨149, true, (46897/125000)⟩, ⟨145, true, (361493/1000000)⟩, ⟨378, true, (181249/500000)⟩, ⟨139, true, (391279/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 8, [0, 57, 13, 58, 48], ⟨489, true, (30581/250000)⟩⟩, ⟨.polynomial 10, [35, 59, 64, 6, 45], ⟨148, true, (88499/500000)⟩⟩, ⟨.polynomial 47, [16, 56, 13, 58, 33], ⟨17, true, (179233/1000000)⟩⟩, ⟨.polynomial 68, [41, 57, 59, 6, 34], ⟨167, true, (46731/500000)⟩⟩, ⟨.polynomial 69, [13, 53, 68, 22, 14], ⟨789, true, (96673/500000)⟩⟩, ⟨.polynomial 14, [18, 54, 69, 30, 17], ⟨479, true, (39181/200000)⟩⟩, ⟨.polynomial 15, [8, 76, 66, 20, 13, 74, 53], ⟨136, true, (12739/62500)⟩⟩, ⟨.polynomial 18, [58, 20, 62, 72, 5, 43, 52], ⟨146, true, (85127/500000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (85127/500000)⟩, ⟨136, true, (12739/62500)⟩, ⟨479, true, (39181/200000)⟩, ⟨789, true, (96673/500000)⟩, ⟨167, true, (46731/500000)⟩, ⟨17, true, (179233/1000000)⟩, ⟨148, true, (88499/500000)⟩, ⟨489, true, (30581/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 70, [53, 40, 8, 15, 7, 41, 21], ⟨138, false, (600589/1000000)⟩⟩, ⟨.polynomial 49, [77, 15, 64, 28, 9, 70, 31], ⟨68, true, (171353/1000000)⟩⟩, ⟨.polynomial 20, [59, 24, 74, 2, 46, 66, 53], ⟨67, true, (53111/250000)⟩⟩, ⟨.polynomial 62, [60, 16, 63, 3, 39, 67, 54], ⟨567, true, (25443/200000)⟩⟩, ⟨.polynomial 21, [12, 14, 11, 36, 25, 63, 57], ⟨146, true, (17391/100000)⟩⟩, ⟨.polynomial 22, [13, 63, 12, 10, 48, 69, 60], ⟨178, true, (65573/500000)⟩⟩, ⟨.polynomial 25, [14, 63, 13, 3, 27, 32, 59], ⟨467, true, (47/320)⟩⟩, ⟨.polynomial 57, [19, 44, 22, 70, 23, 66, 47], ⟨689, true, (27547/125000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (27547/125000)⟩, ⟨467, true, (47/320)⟩, ⟨178, true, (65573/500000)⟩, ⟨146, true, (17391/100000)⟩, ⟨567, true, (25443/200000)⟩, ⟨67, true, (53111/250000)⟩, ⟨68, true, (171353/1000000)⟩, ⟨138, false, (600589/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [86, 34, 84, 22, 17, 32, 43], ⟨346, true, (30923/200000)⟩⟩, ⟨.polynomial 30, [85, 41, 4], ⟨14, true, (113261/200000)⟩⟩, ⟨.polynomial 71, [0, 65, 22], ⟨19, true, (13783/125000)⟩⟩, ⟨.polynomial 51, [87, 8, 4], ⟨47, true, (452319/1000000)⟩⟩, ⟨.polynomial 58, [67, 84, 14], ⟨47, false, (67789/125000)⟩⟩, ⟨.polynomial 31, [88, 18, 75], ⟨15, true, (365233/1000000)⟩⟩, ⟨.polynomial 32, [11, 12, 40], ⟨78, true, (7808/15625)⟩⟩, ⟨.polynomial 33, [12, 87, 72], ⟨69, true, (99611/250000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (99611/250000)⟩, ⟨78, true, (7808/15625)⟩, ⟨15, true, (365233/1000000)⟩, ⟨47, false, (67789/125000)⟩, ⟨47, true, (452319/1000000)⟩, ⟨19, true, (13783/125000)⟩, ⟨14, true, (113261/200000)⟩, ⟨346, true, (30923/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨69, true, (99611/250000)⟩, ⟨78, true, (7808/15625)⟩, ⟨15, true, (365233/1000000)⟩, ⟨47, false, (67789/125000)⟩, ⟨47, true, (452319/1000000)⟩, ⟨19, true, (13783/125000)⟩, ⟨14, true, (113261/200000)⟩, ⟨346, true, (30923/200000)⟩, ⟨689, true, (27547/125000)⟩, ⟨467, true, (47/320)⟩, ⟨178, true, (65573/500000)⟩, ⟨146, true, (17391/100000)⟩, ⟨567, true, (25443/200000)⟩, ⟨67, true, (53111/250000)⟩, ⟨68, true, (171353/1000000)⟩, ⟨138, false, (600589/1000000)⟩, ⟨136, true, (12739/62500)⟩, ⟨479, true, (39181/200000)⟩, ⟨789, true, (96673/500000)⟩, ⟨167, true, (46731/500000)⟩, ⟨17, true, (179233/1000000)⟩, ⟨148, true, (88499/500000)⟩, ⟨489, true, (30581/250000)⟩, ⟨48, true, (160677/1000000)⟩, ⟨145, true, (361493/1000000)⟩, ⟨378, true, (181249/500000)⟩, ⟨49, true, (373447/500000)⟩, ⟨39, true, (549303/1000000)⟩, ⟨478, true, (58703/500000)⟩, ⟨457, true, (175493/1000000)⟩, ⟨678, true, (23183/200000)⟩, ⟨347, false, (240563/500000)⟩, ⟨16, true, (59879/200000)⟩, ⟨169, false, (414557/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 37, 39, 40, 41, 42, 46, 48, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 52, [0, 36, 8], ⟨68, false, (124651/500000)⟩⟩, ⟨.polynomial 52, [15, 1, 9], ⟨89, true, (790173/1000000)⟩⟩, ⟨.polynomial 52, [16, 38, 10], ⟨69, false, (476393/1000000)⟩⟩, ⟨.polynomial 52, [17, 3, 39], ⟨689, false, (11933/40000)⟩⟩, ⟨.polynomial 53, [59, 40, 22], ⟨78, false, (36361/62500)⟩⟩, ⟨.polynomial 59, [12, 21, 16], ⟨134, true, (532349/1000000)⟩⟩, ⟨.polynomial 34, [13, 58, 15], ⟨347, true, (39449/100000)⟩⟩, ⟨.polynomial 38, [54, 24, 48], ⟨149, true, (76381/200000)⟩⟩]
def state52 : List Endpoint := [⟨149, true, (76381/200000)⟩, ⟨347, true, (39449/100000)⟩, ⟨134, true, (532349/1000000)⟩, ⟨78, false, (36361/62500)⟩, ⟨689, false, (11933/40000)⟩, ⟨69, false, (476393/1000000)⟩, ⟨89, true, (790173/1000000)⟩, ⟨68, false, (124651/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [53, 20, 27], ⟨156, true, (313677/1000000)⟩⟩, ⟨.polynomial 72, [51, 42, 5], ⟨189, false, (309941/500000)⟩⟩, ⟨.polynomial 54, [35, 5], ⟨38, true, (78173/500000)⟩⟩, ⟨.polynomial 40, [13], ⟨13, true, (365233/1000000)⟩⟩, ⟨.polynomial 41, [36], ⟨134, false, (638507/1000000)⟩⟩, ⟨.polynomial 41, [7], ⟨145, false, (467651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [17, 23, 27, 72, 3, 68, 39], ⟨368, true, (156371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [18, 24, 28, 73, 71, 63, 58], ⟨569, true, (71687/500000)⟩⟩]
def state53 : List Endpoint := [⟨569, true, (71687/500000)⟩, ⟨368, true, (156371/1000000)⟩, ⟨145, false, (467651/1000000)⟩, ⟨134, false, (638507/1000000)⟩, ⟨13, true, (365233/1000000)⟩, ⟨38, true, (78173/500000)⟩, ⟨189, false, (309941/500000)⟩, ⟨156, true, (313677/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [53, 58, 30, 48, 20, 63, 44], ⟨467, true, (148319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [54, 59, 31, 49, 43, 9, 39], ⟨469, true, (261649/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [15, 58, 73, 31, 17, 54], ⟨78, false, (288923/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [16, 59, 74, 32, 42, 65, 41], ⟨478, true, (14911/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [17, 60, 75, 33, 46, 2], ⟨479, true, (49221/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [18, 61, 76, 34, 19, 29], ⟨789, true, (49319/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [3, 52, 36, 35, 48, 1, 44], ⟨469, true, (269721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,4, true⟩, [59, 1, 78, 24, 46, 61], ⟨47, false, (134017/250000)⟩⟩]
def state54 : List Endpoint := [⟨47, false, (134017/250000)⟩, ⟨469, true, (269721/1000000)⟩, ⟨789, true, (49319/250000)⟩, ⟨479, true, (49221/250000)⟩, ⟨478, true, (14911/125000)⟩, ⟨78, false, (288923/500000)⟩, ⟨469, true, (261649/1000000)⟩, ⟨467, true, (148319/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [55, 7, 76, 31, 12, 30, 44], ⟨16, true, (311391/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [40, 67, 10, 41, 18, 72, 5], ⟨467, true, (74303/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [12, 71, 73, 55, 32, 28], ⟨17, true, (185251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [13, 72, 74, 56, 62, 14], ⟨347, false, (119191/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [14, 73, 75, 57, 22, 81], ⟨137, true, (212521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [15, 74, 76, 58, 15], ⟨457, false, (281651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [16, 75, 77, 59, 41, 21], ⟨167, true, (24241/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [17, 76, 78, 60, 23, 75], ⟨179, true, (47221/500000)⟩⟩]
def state55 : List Endpoint := [⟨179, true, (47221/500000)⟩, ⟨167, true, (24241/250000)⟩, ⟨457, false, (281651/1000000)⟩, ⟨137, true, (212521/1000000)⟩, ⟨347, false, (119191/250000)⟩, ⟨17, true, (185251/1000000)⟩, ⟨467, true, (74303/500000)⟩, ⟨16, true, (311391/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨179, true, (47221/500000)⟩, ⟨167, true, (24241/250000)⟩, ⟨457, false, (281651/1000000)⟩, ⟨137, true, (212521/1000000)⟩, ⟨347, false, (119191/250000)⟩, ⟨17, true, (185251/1000000)⟩, ⟨467, true, (74303/500000)⟩, ⟨16, true, (311391/1000000)⟩, ⟨47, false, (134017/250000)⟩, ⟨469, true, (269721/1000000)⟩, ⟨789, true, (49319/250000)⟩, ⟨479, true, (49221/250000)⟩, ⟨478, true, (14911/125000)⟩, ⟨78, false, (288923/500000)⟩, ⟨569, true, (71687/500000)⟩, ⟨368, true, (156371/1000000)⟩, ⟨145, false, (467651/1000000)⟩, ⟨134, false, (638507/1000000)⟩, ⟨13, true, (365233/1000000)⟩, ⟨189, false, (309941/500000)⟩, ⟨134, true, (532349/1000000)⟩, ⟨69, true, (99611/250000)⟩, ⟨19, true, (13783/125000)⟩, ⟨346, true, (30923/200000)⟩, ⟨689, true, (27547/125000)⟩, ⟨178, true, (65573/500000)⟩, ⟨146, true, (17391/100000)⟩, ⟨567, true, (25443/200000)⟩, ⟨67, true, (53111/250000)⟩, ⟨68, true, (171353/1000000)⟩, ⟨148, true, (88499/500000)⟩, ⟨145, true, (361493/1000000)⟩, ⟨39, true, (549303/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 26, 32, 37, 39, 40, 42, 43, 44, 45, 46, 53, 56, 59, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [33, 0, 11, 44, 55, 18, 32], ⟨37, true, (184379/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [34, 1, 12, 45, 44, 40, 25], ⟨678, true, (14631/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [21, 12, 2, 27, 33, 48, 47], ⟨457, true, (178447/1000000)⟩⟩, ⟨.polynomial 0, [2, 54, 50], ⟨39, true, (277379/500000)⟩⟩, ⟨.polynomial 42, [57, 11, 30], ⟨14, true, (578301/1000000)⟩⟩, ⟨.polynomial 73, [58, 33, 11], ⟨47, true, (9081/20000)⟩⟩, ⟨.polynomial 1, [59, 27, 15], ⟨49, true, (152233/200000)⟩⟩, ⟨.polynomial 1, [43, 60, 16], ⟨69, false, (29281/62500)⟩⟩]
def state56 : List Endpoint := [⟨69, false, (29281/62500)⟩, ⟨49, true, (152233/200000)⟩, ⟨47, true, (9081/20000)⟩, ⟨14, true, (578301/1000000)⟩, ⟨39, true, (277379/500000)⟩, ⟨457, true, (178447/1000000)⟩, ⟨678, true, (14631/125000)⟩, ⟨37, true, (184379/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 43, [60, 13, 50], ⟨15, true, (371251/1000000)⟩⟩, ⟨.polynomial 64, [1, 60, 47], ⟨67, false, (4414/15625)⟩⟩, ⟨.polynomial 65, [38, 39, 8], ⟨78, true, (100169/200000)⟩⟩, ⟨.polynomial 55, [34, 59, 20], ⟨349, true, (64667/125000)⟩⟩, ⟨.polynomial 60, [15, 59, 12], ⟨139, true, (399963/1000000)⟩⟩, ⟨.polynomial 45, [62, 28, 11], ⟨378, true, (366419/1000000)⟩⟩, ⟨.polynomial 3, [11, 58, 56], ⟨145, true, (364447/1000000)⟩⟩, ⟨.polynomial 66, [57, 42, 16], ⟨156, true, (317179/1000000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (317179/1000000)⟩, ⟨145, true, (364447/1000000)⟩, ⟨378, true, (366419/1000000)⟩, ⟨139, true, (399963/1000000)⟩, ⟨349, true, (64667/125000)⟩, ⟨78, true, (100169/200000)⟩, ⟨67, false, (4414/15625)⟩, ⟨15, true, (371251/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 67, [17, 16, 54], ⟨169, true, (142203/500000)⟩⟩, ⟨.polynomial 5, [72, 38, 13, 70, 53], ⟨36, true, (100383/500000)⟩⟩, ⟨.polynomial 56, [73, 48, 13, 68, 35], ⟨48, true, (164439/1000000)⟩⟩, ⟨.polynomial 8, [0, 64, 12, 65, 56], ⟨489, true, (24951/200000)⟩⟩, ⟨.polynomial 10, [40, 66, 70, 5, 54], ⟨148, true, (179867/1000000)⟩⟩, ⟨.polynomial 47, [16, 63, 12, 65, 37], ⟨17, true, (188833/1000000)⟩⟩, ⟨.polynomial 68, [48, 64, 66, 6, 38], ⟨167, true, (97661/1000000)⟩⟩, ⟨.polynomial 74, [17, 61, 74, 29, 13], ⟨479, true, (198399/1000000)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (198399/1000000)⟩, ⟨167, true, (97661/1000000)⟩, ⟨17, true, (188833/1000000)⟩, ⟨148, true, (179867/1000000)⟩, ⟨489, true, (24951/200000)⟩, ⟨48, true, (164439/1000000)⟩, ⟨36, true, (100383/500000)⟩, ⟨169, true, (142203/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 69, [13, 62, 75, 22, 14], ⟨789, true, (40683/200000)⟩⟩, ⟨.polynomial 75, [69, 65, 1, 67, 27], ⟨179, true, (48109/500000)⟩⟩, ⟨.polynomial 14, [19, 64, 77, 35, 18], ⟨479, true, (102319/500000)⟩⟩, ⟨.polynomial 15, [10, 82, 75, 22, 14, 80, 63], ⟨136, true, (208453/1000000)⟩⟩, ⟨.polynomial 76, [66, 83, 75, 81, 76, 22, 64], ⟨367, true, (93579/1000000)⟩⟩, ⟨.polynomial 77, [27, 22, 4, 82, 67, 10, 37], ⟨689, true, (115007/500000)⟩⟩, ⟨.polynomial 18, [69, 23, 73, 52, 9, 51, 65], ⟨146, true, (43977/250000)⟩⟩, ⟨.polynomial 70, [66, 48, 12, 18, 11, 49, 24], ⟨138, false, (14549/25000)⟩⟩]
def state59 : List Endpoint := [⟨138, false, (14549/25000)⟩, ⟨146, true, (43977/250000)⟩, ⟨689, true, (115007/500000)⟩, ⟨367, true, (93579/1000000)⟩, ⟨136, true, (208453/1000000)⟩, ⟨479, true, (102319/500000)⟩, ⟨179, true, (48109/500000)⟩, ⟨789, true, (40683/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨138, false, (14549/25000)⟩, ⟨146, true, (43977/250000)⟩, ⟨689, true, (115007/500000)⟩, ⟨367, true, (93579/1000000)⟩, ⟨136, true, (208453/1000000)⟩, ⟨479, true, (102319/500000)⟩, ⟨179, true, (48109/500000)⟩, ⟨789, true, (40683/200000)⟩, ⟨167, true, (97661/1000000)⟩, ⟨17, true, (188833/1000000)⟩, ⟨148, true, (179867/1000000)⟩, ⟨489, true, (24951/200000)⟩, ⟨48, true, (164439/1000000)⟩, ⟨36, true, (100383/500000)⟩, ⟨169, true, (142203/500000)⟩, ⟨145, true, (364447/1000000)⟩, ⟨378, true, (366419/1000000)⟩, ⟨349, true, (64667/125000)⟩, ⟨69, false, (29281/62500)⟩, ⟨49, true, (152233/200000)⟩, ⟨14, true, (578301/1000000)⟩, ⟨39, true, (277379/500000)⟩, ⟨457, true, (178447/1000000)⟩, ⟨678, true, (14631/125000)⟩, ⟨37, true, (184379/500000)⟩, ⟨347, false, (119191/250000)⟩, ⟨16, true, (311391/1000000)⟩, ⟨469, true, (269721/1000000)⟩, ⟨478, true, (14911/125000)⟩, ⟨78, false, (288923/500000)⟩, ⟨569, true, (71687/500000)⟩, ⟨368, true, (156371/1000000)⟩, ⟨69, true, (99611/250000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 24, 25, 27, 28, 29, 30, 31, 36, 39, 41, 44, 45, 46, 47, 53, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 79, 80, 82, 83, 84, 85, 86, 87] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 49, [48, 16, 41, 24, 12, 3, 25], ⟨68, true, (175683/1000000)⟩⟩, ⟨.polynomial 20, [37, 21, 47, 2, 33, 43, 34], ⟨67, true, (27203/125000)⟩⟩, ⟨.polynomial 62, [38, 17, 40, 3, 32, 44, 35], ⟨567, true, (129089/1000000)⟩⟩, ⟨.polynomial 21, [15, 17, 14, 29, 22, 40, 37], ⟨146, true, (180163/1000000)⟩⟩, ⟨.polynomial 78, [54, 10, 21, 13, 25, 46, 39], ⟨137, true, (6659/31250)⟩⟩, ⟨.polynomial 25, [17, 41, 16, 3, 24, 28, 39], ⟨467, true, (151517/1000000)⟩⟩, ⟨.polynomial 79, [55, 42, 53, 50, 30, 36, 24], ⟨357, true, (118887/500000)⟩⟩, ⟨.polynomial 50, [57, 30, 55, 23, 20, 35, 36], ⟨346, true, (159027/1000000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (159027/1000000)⟩, ⟨357, true, (118887/500000)⟩, ⟨467, true, (151517/1000000)⟩, ⟨137, true, (6659/31250)⟩, ⟨146, true, (180163/1000000)⟩, ⟨567, true, (129089/1000000)⟩, ⟨67, true, (27203/125000)⟩, ⟨68, true, (175683/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 30, [56, 34, 4], ⟨14, true, (292277/500000)⟩⟩, ⟨.polynomial 58, [44, 55, 14], ⟨47, false, (533579/1000000)⟩⟩, ⟨.polynomial 31, [57, 19, 50], ⟨15, true, (374833/1000000)⟩⟩, ⟨.polynomial 32, [9, 10, 34], ⟨78, true, (102071/200000)⟩⟩, ⟨.polynomial 33, [10, 58, 48], ⟨69, true, (50453/125000)⟩⟩, ⟨.polynomial 52, [0, 47, 15], ⟨68, false, (58621/250000)⟩⟩, ⟨.polynomial 52, [13, 1, 16], ⟨89, true, (809321/1000000)⟩⟩, ⟨.polynomial 52, [14, 49, 17], ⟨69, false, (18497/40000)⟩⟩]
def state61 : List Endpoint := [⟨69, false, (18497/40000)⟩, ⟨89, true, (809321/1000000)⟩, ⟨68, false, (58621/250000)⟩, ⟨69, true, (50453/125000)⟩, ⟨78, true, (102071/200000)⟩, ⟨15, true, (374833/1000000)⟩, ⟨47, false, (533579/1000000)⟩, ⟨14, true, (292277/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 52, [15, 3, 50], ⟨689, false, (57763/200000)⟩⟩, ⟨.polynomial 53, [63, 51, 24], ⟨78, false, (571707/1000000)⟩⟩, ⟨.polynomial 59, [10, 22, 14], ⟨134, true, (547643/1000000)⟩⟩, ⟨.polynomial 34, [11, 22, 13], ⟨347, true, (404123/1000000)⟩⟩, ⟨.polynomial 80, [13, 15, 60], ⟨135, true, (271931/500000)⟩⟩, ⟨.polynomial 81, [24, 52, 44], ⟨378, true, (183499/500000)⟩⟩, ⟨.polynomial 38, [64, 27, 28], ⟨149, true, (6154/15625)⟩⟩, ⟨.polynomial 63, [63, 20, 31], ⟨156, true, (1279/4000)⟩⟩]
def state62 : List Endpoint := [⟨156, true, (1279/4000)⟩, ⟨149, true, (6154/15625)⟩, ⟨378, true, (183499/500000)⟩, ⟨135, true, (271931/500000)⟩, ⟨347, true, (404123/1000000)⟩, ⟨134, true, (547643/1000000)⟩, ⟨78, false, (571707/1000000)⟩, ⟨689, false, (57763/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 54, [2, 6], ⟨38, true, (161899/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨13, true, (374833/1000000)⟩⟩, ⟨.polynomial 41, [41], ⟨134, false, (635553/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (452357/1000000)⟩⟩, ⟨.polynomial 82, [7], ⟨345, false, (228069/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,8, false⟩, [19, 23, 27, 77, 4, 74, 7], ⟨368, true, (160321/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 0,8, true⟩, [14, 66, 76, 28, 16, 64], ⟨78, false, (283049/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [15, 67, 77, 29, 43, 72, 42], ⟨478, true, (122311/1000000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (122311/1000000)⟩, ⟨78, false, (283049/500000)⟩, ⟨368, true, (160321/1000000)⟩, ⟨345, false, (228069/500000)⟩, ⟨145, false, (452357/1000000)⟩, ⟨134, false, (635553/1000000)⟩, ⟨13, true, (374833/1000000)⟩, ⟨38, true, (161899/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨478, true, (122311/1000000)⟩, ⟨78, false, (283049/500000)⟩, ⟨368, true, (160321/1000000)⟩, ⟨345, false, (228069/500000)⟩, ⟨145, false, (452357/1000000)⟩, ⟨134, false, (635553/1000000)⟩, ⟨13, true, (374833/1000000)⟩, ⟨156, true, (1279/4000)⟩, ⟨149, true, (6154/15625)⟩, ⟨347, true, (404123/1000000)⟩, ⟨689, false, (57763/200000)⟩, ⟨69, false, (18497/40000)⟩, ⟨89, true, (809321/1000000)⟩, ⟨69, true, (50453/125000)⟩, ⟨78, true, (102071/200000)⟩, ⟨14, true, (292277/500000)⟩, ⟨346, true, (159027/1000000)⟩, ⟨467, true, (151517/1000000)⟩, ⟨146, true, (180163/1000000)⟩, ⟨67, true, (27203/125000)⟩, ⟨68, true, (175683/1000000)⟩, ⟨138, false, (14549/25000)⟩, ⟨689, true, (115007/500000)⟩, ⟨367, true, (93579/1000000)⟩, ⟨136, true, (208453/1000000)⟩, ⟨17, true, (188833/1000000)⟩, ⟨148, true, (179867/1000000)⟩, ⟨489, true, (24951/200000)⟩, ⟨48, true, (164439/1000000)⟩, ⟨49, true, (152233/200000)⟩, ⟨39, true, (277379/500000)⟩, ⟨457, true, (178447/1000000)⟩, ⟨678, true, (14631/125000)⟩, ⟨347, false, (119191/250000)⟩, ⟨469, true, (269721/1000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 15, 16, 17, 19, 20, 23, 24, 26, 28, 30, 31, 32, 34, 35, 36, 41, 42, 43, 44, 51, 53, 54, 55, 57, 59, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,9, false⟩, [11, 38, 47, 19, 29, 34], ⟨479, true, (8293/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [12, 39, 48, 20, 13, 23], ⟨789, true, (3266/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [3, 34, 22, 21, 31, 1, 29], ⟨469, true, (56393/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 35, 23, 22, 15, 1], ⟨689, true, (116103/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,4, true⟩, [40, 2, 51, 18, 32, 41], ⟨47, false, (8194/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 22, 28, 21, 11, 20, 30], ⟨16, true, (20351/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [27, 45, 8, 30, 15, 49, 6], ⟨467, true, (153217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [11, 48, 50, 38, 10, 12], ⟨347, false, (117001/250000)⟩⟩]
def state64 : List Endpoint := [⟨347, false, (117001/250000)⟩, ⟨467, true, (153217/1000000)⟩, ⟨16, true, (20351/62500)⟩, ⟨47, false, (8194/15625)⟩, ⟨689, true, (116103/500000)⟩, ⟨469, true, (56393/200000)⟩, ⟨789, true, (3266/15625)⟩, ⟨479, true, (8293/40000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,6, false⟩, [12, 49, 51, 39, 26, 15], ⟨167, true, (102777/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,9, true⟩, [13, 50, 52, 40, 17, 49], ⟨179, true, (25023/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [45, 0, 9, 53, 59, 16, 40], ⟨37, true, (375437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 1, 10, 54, 53, 50, 7], ⟨678, true, (59641/500000)⟩⟩, ⟨.polynomial 0, [1, 59, 56], ⟨39, true, (561437/1000000)⟩⟩, ⟨.polynomial 42, [61, 7, 31], ⟨14, true, (598779/1000000)⟩⟩, ⟨.polynomial 73, [62, 33, 7], ⟨47, true, (463841/1000000)⟩⟩, ⟨.polynomial 1, [63, 28, 12], ⟨49, true, (778589/1000000)⟩⟩]
def state65 : List Endpoint := [⟨49, true, (778589/1000000)⟩, ⟨47, true, (463841/1000000)⟩, ⟨14, true, (598779/1000000)⟩, ⟨39, true, (561437/1000000)⟩, ⟨678, true, (59641/500000)⟩, ⟨37, true, (375437/1000000)⟩, ⟨179, true, (25023/250000)⟩, ⟨167, true, (102777/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨49, true, (778589/1000000)⟩, ⟨47, true, (463841/1000000)⟩, ⟨14, true, (598779/1000000)⟩, ⟨39, true, (561437/1000000)⟩, ⟨678, true, (59641/500000)⟩, ⟨37, true, (375437/1000000)⟩, ⟨179, true, (25023/250000)⟩, ⟨167, true, (102777/1000000)⟩, ⟨347, false, (117001/250000)⟩, ⟨47, false, (8194/15625)⟩, ⟨469, true, (56393/200000)⟩, ⟨368, true, (160321/1000000)⟩, ⟨134, false, (635553/1000000)⟩, ⟨689, false, (57763/200000)⟩, ⟨69, true, (50453/125000)⟩, ⟨67, true, (27203/125000)⟩, ⟨68, true, (175683/1000000)⟩, ⟨367, true, (93579/1000000)⟩, ⟨148, true, (179867/1000000)⟩, ⟨89, false, (434060644561/500000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 18, 21, 26, 29, 35, 36, 39, 42, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 1, [20, 29, 10], ⟨69, false, (114063/250000)⟩⟩, ⟨.polynomial 64, [0, 29, 22], ⟨67, false, (67563/250000)⟩⟩, ⟨.polynomial 65, [17, 18, 6], ⟨78, true, (512589/1000000)⟩⟩, ⟨.polynomial 45, [20, 14, 7], ⟨378, true, (186591/500000)⟩⟩, ⟨.polynomial 67, [11, 10, 25], ⟨169, true, (295869/1000000)⟩⟩, ⟨.polynomial 5, [35, 19, 8, 34, 25], ⟨36, true, (50829/250000)⟩⟩, ⟨.polynomial 56, [36, 24, 8, 33, 18], ⟨48, true, (33901/200000)⟩⟩, ⟨.polynomial 83, [30, 2, 17, 29, 20], ⟨146, true, (37213/200000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (37213/200000)⟩, ⟨48, true, (33901/200000)⟩, ⟨36, true, (50829/250000)⟩, ⟨169, true, (295869/1000000)⟩, ⟨378, true, (186591/500000)⟩, ⟨78, true, (512589/1000000)⟩, ⟨67, false, (67563/250000)⟩, ⟨69, false, (114063/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [5, 29, 36, 12, 6], ⟨789, true, (217441/1000000)⟩⟩, ⟨.polynomial 76, [30, 39, 34, 38, 35, 10, 29], ⟨367, true, (47337/500000)⟩⟩, ⟨.polynomial 77, [14, 10, 1, 39, 31, 3, 19], ⟨689, true, (61429/250000)⟩⟩, ⟨.polynomial 49, [40, 7, 34, 16, 4, 1, 19], ⟨68, true, (45763/250000)⟩⟩, ⟨.polynomial 84, [6, 36, 2, 14, 17, 4, 24], ⟨67, true, (11443/50000)⟩⟩, ⟨.polynomial 33, [0, 41, 34], ⟨69, true, (20743/50000)⟩⟩, ⟨.polynomial 52, [2, 33, 3], ⟨69, false, (219677/500000)⟩⟩, ⟨.polynomial 52, [3, 1, 34], ⟨689, false, (27021/100000)⟩⟩]
def state67 : List Endpoint := [⟨689, false, (27021/100000)⟩, ⟨69, false, (219677/500000)⟩, ⟨69, true, (20743/50000)⟩, ⟨67, true, (11443/50000)⟩, ⟨68, true, (45763/250000)⟩, ⟨689, true, (61429/250000)⟩, ⟨367, true, (47337/500000)⟩, ⟨789, true, (217441/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨689, false, (27021/100000)⟩, ⟨69, false, (219677/500000)⟩, ⟨67, true, (11443/50000)⟩, ⟨68, true, (45763/250000)⟩, ⟨678, true, (59641/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 3, 4, 20, 37, 44] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 6,8, true⟩, [1, 5, 6, 2, 3, 0], ⟨678, false, (11707/100000)⟩⟩]
def state68 : List Endpoint := [⟨678, false, (11707/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAQS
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 5) (u := 0) (low := (59641/500000)) (high := (11707/100000))
    hstate68 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmppp
