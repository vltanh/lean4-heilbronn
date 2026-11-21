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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmmm

/-! The scalar contradiction of the CR/SH route Rpmmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmpmp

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

def facts : List SFact := [Bracket.fact (3,5,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,1) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23221749806783/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((37542149706123/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11058200993/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((42139779/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8921862503/110440000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((18039368579/552200000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6719298502417/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,6,8) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 3, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht15 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb22 := (Bracket.fact (5,2,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (3,5,7) true) :=
    Plucker.infer_sound (p := ⟨3,0,5,7,9⟩) ht22
      (by decide : Plucker.infer ⟨3,0,5,7,9⟩ tb22 = some (Bracket.fact (3,5,7) true))
  let tb23 := (Bracket.fact (3,5,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (339164243651/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((339164243651/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (143376897/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((143376897/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52603973147/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52603973147/63001000000))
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
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (107623103/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107623103/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (265835756349/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-265835756349/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (1,[269, 479]), (-1,[279, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 5 2 3 8 9
def clause : Clause := [[(-1,[238, 59]), (-1,[389, 25]), (1,[289, 35]), (-1,[239, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 2 3 8 9
def clause : Clause := [[(-1,[238, 79]), (-1,[389, 27]), (1,[289, 37]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 4 0 1 8 9
def clause : Clause := [[(-1,[18, 249]), (-1,[189, 24]), (1,[89, 124]), (-1,[19, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (-1,[78, 579]), (1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 8 2 4 6 9
def clause : Clause := [[(-1,[246, 789]), (1,[469, 278]), (-1,[269, 478]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    signed_clause hs C108.terms (by
      have h := p.upper_area.2
      norm_num [C108.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 72, 22], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [2, 37, 27], ⟨479, false, (374603/1000000)⟩⟩, ⟨.polynomial 2, [91, 79, 89, 86, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [85, 77, 83, 82, 17], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 4, [81, 77, 80, 78, 16], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [83, 74, 81, 75, 19], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [94, 62, 92, 67, 15], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [71, 60, 69, 62, 15], ⟨268, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨268, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨479, false, (374603/1000000)⟩, ⟨69, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 46, 88, 48, 24], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 9, [4, 47, 86, 49, 25], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 10, [87, 47, 86, 48, 26], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [85, 46, 84, 2, 11], ⟨14, true, (130169/1000000)⟩⟩, ⟨.polynomial 12, [75, 54, 66, 62, 10], ⟨237, true, (13853/100000)⟩⟩, ⟨.polynomial 13, [93, 2, 82, 51, 27], ⟨489, true, (107401/1000000)⟩⟩, ⟨.polynomial 14, [91, 42, 86, 4, 27], ⟨568, true, (122091/1000000)⟩⟩, ⟨.polynomial 15, [82, 1, 68, 64, 18], ⟨248, true, (54007/500000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (54007/500000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨237, true, (13853/100000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨158, true, (73633/250000)⟩, ⟨148, true, (32193/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 51, 89, 77, 31], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [90, 6, 86, 48, 17], ⟨59, true, (21567/200000)⟩⟩, ⟨.polynomial 18, [79, 60, 72, 66, 29], ⟨479, true, (120173/1000000)⟩⟩, ⟨.polynomial 19, [76, 5, 72, 56, 27], ⟨589, true, (107823/1000000)⟩⟩, ⟨.polynomial 20, [72, 98, 56, 105, 70, 15, 36], ⟨137, true, (7837/50000)⟩⟩, ⟨.polynomial 21, [64, 3, 62, 99, 63, 98, 39], ⟨789, true, (27513/200000)⟩⟩, ⟨.polynomial 22, [50, 83, 47, 86, 49, 6, 31], ⟨689, true, (68811/500000)⟩⟩, ⟨.polynomial 23, [51, 84, 57, 6, 14, 78, 28], ⟨146, true, (63213/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (63213/500000)⟩, ⟨689, true, (68811/500000)⟩, ⟨789, true, (27513/200000)⟩, ⟨137, true, (7837/50000)⟩, ⟨589, true, (107823/1000000)⟩, ⟨479, true, (120173/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨129, true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [21, 68, 93, 92, 17, 69, 29], ⟨36, true, (11943/125000)⟩⟩, ⟨.polynomial 25, [83, 67, 5, 12, 82, 68, 30], ⟨357, true, (67727/500000)⟩⟩, ⟨.polynomial 26, [54, 109, 98, 73, 100, 70, 29], ⟨16, true, (112813/1000000)⟩⟩, ⟨.polynomial 27, [114, 63, 86, 15, 105, 92, 29], ⟨27, true, (69077/500000)⟩⟩, ⟨.polynomial 28, [113, 64, 2, 16, 106, 80, 30], ⟨37, true, (84887/500000)⟩⟩, ⟨.polynomial 29, [71, 94, 83, 81, 95, 65, 30], ⟨237, true, (47577/250000)⟩⟩, ⟨.polynomial 30, [53, 95, 84, 6, 85, 66, 31], ⟨267, true, (2803/20000)⟩⟩, ⟨.polynomial 31, [105, 12, 100, 67, 104, 64, 31], ⟨47, true, (30933/200000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (30933/200000)⟩, ⟨267, true, (2803/20000)⟩, ⟨237, true, (47577/250000)⟩, ⟨37, true, (84887/500000)⟩, ⟨27, true, (69077/500000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨357, true, (67727/500000)⟩, ⟨36, true, (11943/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨47, true, (30933/200000)⟩, ⟨267, true, (2803/20000)⟩, ⟨237, true, (47577/250000)⟩, ⟨37, true, (84887/500000)⟩, ⟨27, true, (69077/500000)⟩, ⟨16, true, (112813/1000000)⟩, ⟨36, true, (11943/125000)⟩, ⟨689, true, (68811/500000)⟩, ⟨789, true, (27513/200000)⟩, ⟨137, true, (7837/50000)⟩, ⟨589, true, (107823/1000000)⟩, ⟨479, true, (120173/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨248, true, (54007/500000)⟩, ⟨568, true, (122091/1000000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨479, false, (374603/1000000)⟩, ⟨69, false, (138099/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52603973147/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 58, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 74, 75, 76, 78, 81, 83, 84, 85, 86, 89, 91, 92, 93, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 118, 120, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [53, 78, 79, 51, 81, 49, 36], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 33, [43, 78, 19, 46, 75, 0, 23], ⟨67, true, (21923/200000)⟩⟩, ⟨.polynomial 34, [81, 44, 12, 0, 14, 45, 35], ⟨567, true, (49281/500000)⟩⟩, ⟨.polynomial 35, [17, 45, 19, 4, 71, 46, 30], ⟨467, true, (10227/100000)⟩⟩, ⟨.polynomial 36, [84, 11, 77, 51, 83, 46, 25], ⟨578, true, (29917/200000)⟩⟩, ⟨.polynomial 37, [89, 47, 74, 23, 87, 69, 25], ⟨26, true, (3687/31250)⟩⟩, ⟨.polynomial 38, [0, 88, 75], ⟨24, true, (18999/62500)⟩⟩, ⟨.polynomial 39, [11, 87, 73], ⟨25, true, (162077/500000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (162077/500000)⟩, ⟨24, true, (18999/62500)⟩, ⟨26, true, (3687/31250)⟩, ⟨578, true, (29917/200000)⟩, ⟨467, true, (10227/100000)⟩, ⟨567, true, (49281/500000)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [46, 11, 88], ⟨357, false, (613721/1000000)⟩⟩, ⟨.polynomial 41, [9, 89, 63], ⟨45, true, (68133/200000)⟩⟩, ⟨.polynomial 42, [10, 28, 21], ⟨49, true, (378077/1000000)⟩⟩, ⟨.polynomial 43, [91, 9, 8], ⟨56, true, (301177/1000000)⟩⟩, ⟨.polynomial 44, [17, 87, 57], ⟨18, true, (298813/1000000)⟩⟩, ⟨.polynomial 45, [11, 88, 56], ⟨78, true, (59123/200000)⟩⟩, ⟨.polynomial 46, [12, 32, 56], ⟨69, true, (152927/500000)⟩⟩, ⟨.polynomial 47, [90, 48, 22], ⟨69, false, (645873/1000000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (645873/1000000)⟩, ⟨69, true, (152927/500000)⟩, ⟨78, true, (59123/200000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨56, true, (301177/1000000)⟩, ⟨49, true, (378077/1000000)⟩, ⟨45, true, (68133/200000)⟩, ⟨357, false, (613721/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [18, 80, 72], ⟨239, true, (94077/250000)⟩⟩, ⟨.polynomial 49, [86, 18, 13], ⟨247, true, (16771/50000)⟩⟩, ⟨.polynomial 50, [19, 35, 61], ⟨278, true, (336389/1000000)⟩⟩, ⟨.polynomial 51, [20, 83, 61], ⟨269, true, (6523/20000)⟩⟩, ⟨.polynomial 52, [71, 31, 64], ⟨149, true, (306173/1000000)⟩⟩, ⟨.polynomial 53, [70, 16, 20], ⟨158, true, (386263/1000000)⟩⟩, ⟨.polynomial 54, [21, 66, 30], ⟨189, true, (374243/1000000)⟩⟩, ⟨.polynomial 55, [80, 14], ⟨358, true, (111621/1000000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (111621/1000000)⟩, ⟨189, true, (374243/1000000)⟩, ⟨158, true, (386263/1000000)⟩, ⟨149, true, (306173/1000000)⟩, ⟨269, true, (6523/20000)⟩, ⟨278, true, (336389/1000000)⟩, ⟨247, true, (16771/50000)⟩, ⟨239, true, (94077/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [79], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [66, 94, 107, 19, 65, 61], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [66, 92, 106, 30, 67, 58], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 88, 109, 33, 105, 36, 78], ⟨167, true, (100099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 84, 46, 31, 107, 4, 38], ⟨578, true, (4331/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [3, 26, 27, 109, 110, 82, 79], ⟨478, true, (123707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 45, 105, 18, 49, 17], ⟨16, true, (11363/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 2, 17, 111, 66], ⟨78, false, (122051/200000)⟩⟩]
def state7 : List Endpoint := [⟨78, false, (122051/200000)⟩, ⟨16, true, (11363/100000)⟩, ⟨478, true, (123707/1000000)⟩, ⟨578, true, (4331/25000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 3, 18, 112, 44, 104], ⟨79, true, (55003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [68, 4, 19, 113, 72, 59, 93], ⟨347, false, (25961/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 5, 20, 114, 110, 82, 11], ⟨179, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [69, 80, 110, 4, 25, 90, 88], ⟨456, true, (146561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [70, 81, 111, 5, 36, 87, 6], ⟨467, true, (105249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [71, 82, 112, 6, 26, 16, 53], ⟨469, true, (165381/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [72, 83, 113, 7, 117, 16], ⟨568, true, (133421/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [23, 81, 6, 37, 29, 3, 91], ⟨457, true, (17223/125000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (17223/125000)⟩, ⟨568, true, (133421/1000000)⟩, ⟨469, true, (165381/1000000)⟩, ⟨467, true, (105249/1000000)⟩, ⟨456, true, (146561/1000000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨347, false, (25961/40000)⟩, ⟨79, true, (55003/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (17223/125000)⟩, ⟨568, true, (133421/1000000)⟩, ⟨469, true, (165381/1000000)⟩, ⟨467, true, (105249/1000000)⟩, ⟨456, true, (146561/1000000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨347, false, (25961/40000)⟩, ⟨79, true, (55003/500000)⟩, ⟨78, false, (122051/200000)⟩, ⟨478, true, (123707/1000000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, true, (306173/1000000)⟩, ⟨269, true, (6523/20000)⟩, ⟨278, true, (336389/1000000)⟩, ⟨247, true, (16771/50000)⟩, ⟨239, true, (94077/250000)⟩, ⟨69, false, (645873/1000000)⟩, ⟨69, true, (152927/500000)⟩, ⟨18, true, (298813/1000000)⟩, ⟨25, true, (162077/500000)⟩, ⟨24, true, (18999/62500)⟩, ⟨67, true, (21923/200000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (30933/200000)⟩, ⟨267, true, (2803/20000)⟩, ⟨237, true, (47577/250000)⟩, ⟨27, true, (69077/500000)⟩, ⟨689, true, (68811/500000)⟩, ⟨789, true, (27513/200000)⟩, ⟨137, true, (7837/50000)⟩, ⟨589, true, (107823/1000000)⟩, ⟨59, true, (21567/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨248, true, (54007/500000)⟩, ⟨489, true, (107401/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 19, 20, 21, 22, 23, 24, 25, 27, 32, 33, 38, 39, 40, 41, 42, 44, 47, 48, 49, 50, 52, 53, 54, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 119, 120, 121, 122, 123, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [18, 54, 7, 23, 84, 1, 32], ⟨578, true, (196587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 56, 83, 24, 85, 0], ⟨568, true, (135721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [13, 5, 28, 80, 82, 71, 68], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [48, 5, 17, 81, 82, 37], ⟨126, true, (175303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [49, 6, 18, 82, 39, 76], ⟨268, true, (113829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [50, 7, 19, 83, 50], ⟨269, false, (309057/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [51, 8, 20, 84, 51], ⟨469, false, (91469/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [52, 9, 21, 85, 50, 45], ⟨169, false, (63617/125000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (63617/125000)⟩, ⟨469, false, (91469/200000)⟩, ⟨269, false, (309057/500000)⟩, ⟨268, true, (113829/1000000)⟩, ⟨126, true, (175303/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨568, true, (135721/1000000)⟩, ⟨578, true, (196587/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [52, 64, 3, 4, 24, 69, 17], ⟨467, true, (63191/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [53, 65, 4, 5, 86, 22, 45], ⟨469, true, (99827/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [4, 64, 83, 36, 87, 0], ⟨479, true, (134457/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [53, 40, 25, 6, 99, 31, 94], ⟨16, true, (10599/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [54, 42, 85, 27, 100, 32, 95], ⟨17, true, (114837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [19, 4, 81, 83, 102, 35, 41], ⟨26, true, (64851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [53, 73, 75, 14, 36, 35, 102], ⟨27, true, (164983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 74, 76, 15, 56, 27], ⟨347, false, (28997/50000)⟩⟩]
def state10 : List Endpoint := [⟨347, false, (28997/50000)⟩, ⟨27, true, (164983/1000000)⟩, ⟨26, true, (64851/500000)⟩, ⟨17, true, (114837/1000000)⟩, ⟨16, true, (10599/62500)⟩, ⟨479, true, (134457/1000000)⟩, ⟨469, true, (99827/500000)⟩, ⟨467, true, (63191/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [54, 21, 5, 77, 103, 4, 35], ⟨67, true, (146679/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 22, 6, 78, 103, 37, 98], ⟨78, true, (352597/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [56, 23, 7, 79, 56], ⟨479, false, (172381/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 24, 8, 80, 79, 75, 48], ⟨678, true, (50201/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [12, 74, 25, 30, 84, 24, 82], ⟨457, true, (34979/250000)⟩⟩, ⟨.polynomial 57, [7, 108, 99], ⟨24, true, (157851/500000)⟩⟩, ⟨.polynomial 58, [7, 107, 97], ⟨25, true, (350983/1000000)⟩⟩, ⟨.polynomial 59, [48, 30, 12], ⟨49, true, (49891/125000)⟩⟩]
def state11 : List Endpoint := [⟨49, true, (49891/125000)⟩, ⟨25, true, (350983/1000000)⟩, ⟨24, true, (157851/500000)⟩, ⟨457, true, (34979/250000)⟩, ⟨678, true, (50201/500000)⟩, ⟨479, false, (172381/500000)⟩, ⟨78, true, (352597/1000000)⟩, ⟨67, true, (146679/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [74, 109, 23], ⟨78, false, (146727/250000)⟩⟩, ⟨.polynomial 61, [13, 107, 81], ⟨18, true, (5556/15625)⟩⟩, ⟨.polynomial 62, [9, 33, 80], ⟨69, true, (69937/200000)⟩⟩, ⟨.polynomial 63, [105, 53, 18], ⟨247, true, (89883/250000)⟩⟩, ⟨.polynomial 64, [73, 106, 18], ⟨269, false, (583841/1000000)⟩⟩, ⟨.polynomial 65, [105, 24, 27], ⟨258, true, (6851/20000)⟩⟩, ⟨.polynomial 66, [100, 98, 21], ⟨347, true, (156191/500000)⟩⟩, ⟨.polynomial 67, [101, 98, 21], ⟨349, true, (192827/500000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (192827/500000)⟩, ⟨347, true, (156191/500000)⟩, ⟨258, true, (6851/20000)⟩, ⟨269, false, (583841/1000000)⟩, ⟨247, true, (89883/250000)⟩, ⟨69, true, (69937/200000)⟩, ⟨18, true, (5556/15625)⟩, ⟨78, false, (146727/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨349, true, (192827/500000)⟩, ⟨347, true, (156191/500000)⟩, ⟨258, true, (6851/20000)⟩, ⟨269, false, (583841/1000000)⟩, ⟨247, true, (89883/250000)⟩, ⟨69, true, (69937/200000)⟩, ⟨18, true, (5556/15625)⟩, ⟨78, false, (146727/250000)⟩, ⟨49, true, (49891/125000)⟩, ⟨25, true, (350983/1000000)⟩, ⟨24, true, (157851/500000)⟩, ⟨457, true, (34979/250000)⟩, ⟨678, true, (50201/500000)⟩, ⟨479, false, (172381/500000)⟩, ⟨78, true, (352597/1000000)⟩, ⟨67, true, (146679/1000000)⟩, ⟨347, false, (28997/50000)⟩, ⟨27, true, (164983/1000000)⟩, ⟨17, true, (114837/1000000)⟩, ⟨16, true, (10599/62500)⟩, ⟨479, true, (134457/1000000)⟩, ⟨469, true, (99827/500000)⟩, ⟨467, true, (63191/500000)⟩, ⟨469, false, (91469/200000)⟩, ⟨268, true, (113829/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨578, true, (196587/1000000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨478, true, (123707/1000000)⟩, ⟨167, true, (100099/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨269, true, (6523/20000)⟩, ⟨239, true, (94077/250000)⟩, ⟨178, true, (71839/500000)⟩, ⟨237, true, (47577/250000)⟩, ⟨689, true, (68811/500000)⟩, ⟨789, true, (27513/200000)⟩, ⟨137, true, (7837/50000)⟩, ⟨59, true, (21567/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨248, true, (54007/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (265835756349/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 27, 29, 31, 37, 41, 42, 43, 44, 46, 49, 56, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [38, 67, 27], ⟨139, true, (372581/1000000)⟩⟩, ⟨.polynomial 69, [70, 26, 13], ⟨378, true, (19711/62500)⟩⟩, ⟨.polynomial 70, [27, 70, 38], ⟨389, true, (88149/250000)⟩⟩, ⟨.polynomial 1, [67, 23, 30], ⟨149, true, (175149/500000)⟩⟩, ⟨.polynomial 71, [66, 30, 38], ⟨158, true, (86653/200000)⟩⟩, ⟨.polynomial 72, [34, 32, 63], ⟨169, true, (15797/50000)⟩⟩, ⟨.polynomial 73, [40, 33, 43], ⟨189, true, (101021/250000)⟩⟩, ⟨.polynomial 4, [91, 90, 46, 13, 59], ⟨15, true, (14673/125000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (14673/125000)⟩, ⟨189, true, (101021/250000)⟩, ⟨169, true, (15797/50000)⟩, ⟨158, true, (86653/200000)⟩, ⟨149, true, (175149/500000)⟩, ⟨389, true, (88149/250000)⟩, ⟨378, true, (19711/62500)⟩, ⟨139, true, (372581/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 5, [93, 89, 47, 22, 62], ⟨79, true, (14627/125000)⟩⟩, ⟨.polynomial 6, [19, 49, 97, 86, 59], ⟨29, true, (56847/500000)⟩⟩, ⟨.polynomial 74, [90, 87, 43, 51, 56], ⟨234, true, (12001/100000)⟩⟩, ⟨.polynomial 75, [52, 76, 88, 77, 62], ⟨489, true, (108097/1000000)⟩⟩, ⟨.polynomial 10, [96, 77, 51, 78, 67], ⟨589, true, (108073/1000000)⟩⟩, ⟨.polynomial 76, [100, 45, 18, 91, 36], ⟨26, true, (137429/1000000)⟩⟩, ⟨.polynomial 77, [100, 9, 20, 80, 68], ⟨148, true, (175643/1000000)⟩⟩, ⟨.polynomial 78, [99, 27, 97, 41, 22], ⟨568, true, (9367/62500)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (9367/62500)⟩, ⟨148, true, (175643/1000000)⟩, ⟨26, true, (137429/1000000)⟩, ⟨589, true, (108073/1000000)⟩, ⟨489, true, (108097/1000000)⟩, ⟨234, true, (12001/100000)⟩, ⟨29, true, (56847/500000)⟩, ⟨79, true, (14627/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [96, 4, 88, 86, 61], ⟨248, true, (27027/250000)⟩⟩, ⟨.polynomial 79, [7, 10, 100, 89, 69], ⟨129, true, (31513/250000)⟩⟩, ⟨.polynomial 17, [101, 5, 99, 79, 60], ⟨59, true, (21621/200000)⟩⟩, ⟨.polynomial 80, [96, 77, 92, 40, 22], ⟨479, true, (2847/20000)⟩⟩, ⟨.polynomial 81, [100, 1, 17, 29, 53, 104, 66], ⟨35, true, (450621/1000000)⟩⟩, ⟨.polynomial 82, [100, 106, 85, 30, 25, 13, 76], ⟨127, true, (167693/1000000)⟩⟩, ⟨.polynomial 20, [93, 107, 86, 1, 23, 14, 77], ⟨137, true, (17167/100000)⟩⟩, ⟨.polynomial 21, [21, 4, 20, 108, 90, 107, 79], ⟨789, true, (74973/500000)⟩⟩]
def state15 : List Endpoint := [⟨789, true, (74973/500000)⟩, ⟨137, true, (17167/100000)⟩, ⟨127, true, (167693/1000000)⟩, ⟨35, true, (450621/1000000)⟩, ⟨479, true, (2847/20000)⟩, ⟨59, true, (21621/200000)⟩, ⟨129, true, (31513/250000)⟩, ⟨248, true, (27027/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [104, 15, 21, 41, 57, 38, 70], ⟨37, true, (115083/500000)⟩⟩, ⟨.polynomial 84, [19, 14, 93, 104, 24, 103, 74], ⟨136, true, (129413/1000000)⟩⟩, ⟨.polynomial 85, [32, 58, 19, 12, 109, 50, 78], ⟨126, true, (207751/1000000)⟩⟩, ⟨.polynomial 23, [86, 104, 90, 9, 12, 59, 73], ⟨146, true, (152369/1000000)⟩⟩, ⟨.polynomial 25, [30, 95, 15, 63, 102, 26, 74], ⟨357, true, (160199/1000000)⟩⟩, ⟨.polynomial 29, [96, 108, 102, 100, 62, 93, 72], ⟨237, true, (206451/1000000)⟩⟩, ⟨.polynomial 30, [88, 109, 103, 2, 62, 94, 73], ⟨267, true, (38069/250000)⟩⟩, ⟨.polynomial 86, [111, 52, 28, 109, 64, 94, 77], ⟨346, true, (24631/250000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (24631/250000)⟩, ⟨267, true, (38069/250000)⟩, ⟨237, true, (206451/1000000)⟩, ⟨357, true, (160199/1000000)⟩, ⟨146, true, (152369/1000000)⟩, ⟨126, true, (207751/1000000)⟩, ⟨136, true, (129413/1000000)⟩, ⟨37, true, (115083/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [38, 12, 113, 96, 115, 60, 74], ⟨47, true, (183571/1000000)⟩⟩, ⟨.polynomial 87, [39, 93, 26, 118, 116, 59, 85], ⟨157, true, (101463/1000000)⟩⟩, ⟨.polynomial 88, [120, 28, 22, 53, 42, 93, 86], ⟨146, true, (163831/1000000)⟩⟩, ⟨.polynomial 32, [101, 53, 119, 99, 121, 1, 90], ⟨178, true, (150043/1000000)⟩⟩, ⟨.polynomial 89, [32, 61, 35, 99, 36, 95, 67], ⟨689, true, (157063/1000000)⟩⟩, ⟨.polynomial 37, [47, 95, 115, 28, 124, 110, 50], ⟨26, true, (141813/1000000)⟩⟩, ⟨.polynomial 38, [0, 125, 116], ⟨24, true, (327813/1000000)⟩⟩, ⟨.polynomial 41, [6, 124, 50], ⟨45, true, (416487/1000000)⟩⟩]
def state17 : List Endpoint := [⟨45, true, (416487/1000000)⟩, ⟨24, true, (327813/1000000)⟩, ⟨26, true, (141813/1000000)⟩, ⟨689, true, (157063/1000000)⟩, ⟨178, true, (150043/1000000)⟩, ⟨146, true, (163831/1000000)⟩, ⟨157, true, (101463/1000000)⟩, ⟨47, true, (183571/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨45, true, (416487/1000000)⟩, ⟨24, true, (327813/1000000)⟩, ⟨26, true, (141813/1000000)⟩, ⟨689, true, (157063/1000000)⟩, ⟨178, true, (150043/1000000)⟩, ⟨146, true, (163831/1000000)⟩, ⟨157, true, (101463/1000000)⟩, ⟨47, true, (183571/1000000)⟩, ⟨346, true, (24631/250000)⟩, ⟨267, true, (38069/250000)⟩, ⟨237, true, (206451/1000000)⟩, ⟨357, true, (160199/1000000)⟩, ⟨126, true, (207751/1000000)⟩, ⟨136, true, (129413/1000000)⟩, ⟨37, true, (115083/500000)⟩, ⟨789, true, (74973/500000)⟩, ⟨137, true, (17167/100000)⟩, ⟨127, true, (167693/1000000)⟩, ⟨479, true, (2847/20000)⟩, ⟨59, true, (21621/200000)⟩, ⟨248, true, (27027/250000)⟩, ⟨568, true, (9367/62500)⟩, ⟨589, true, (108073/1000000)⟩, ⟨489, true, (108097/1000000)⟩, ⟨79, true, (14627/125000)⟩, ⟨378, true, (19711/62500)⟩, ⟨269, false, (583841/1000000)⟩, ⟨18, true, (5556/15625)⟩, ⟨78, false, (146727/250000)⟩, ⟨25, true, (350983/1000000)⟩, ⟨457, true, (34979/250000)⟩, ⟨678, true, (50201/500000)⟩, ⟨78, true, (352597/1000000)⟩, ⟨67, true, (146679/1000000)⟩, ⟨347, false, (28997/50000)⟩, ⟨27, true, (164983/1000000)⟩, ⟨17, true, (114837/1000000)⟩, ⟨16, true, (10599/62500)⟩, ⟨469, true, (99827/500000)⟩, ⟨467, true, (63191/500000)⟩, ⟨268, true, (113829/1000000)⟩, ⟨578, true, (196587/1000000)⟩, ⟨179, true, (122841/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 31, 38, 43, 46, 47, 49, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 64, 66, 67, 70, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [33, 24, 59], ⟨69, true, (71339/200000)⟩⟩, ⟨.polynomial 47, [82, 54, 4], ⟨69, false, (9788/15625)⟩⟩, ⟨.polynomial 48, [12, 75, 69], ⟨239, true, (392451/1000000)⟩⟩, ⟨.polynomial 90, [81, 15, 8], ⟨124, true, (232291/500000)⟩⟩, ⟨.polynomial 49, [82, 13, 43], ⟨247, true, (185829/500000)⟩⟩, ⟨.polynomial 50, [14, 45, 36], ⟨278, true, (366507/1000000)⟩⟩, ⟨.polynomial 51, [15, 79, 65], ⟨269, true, (84569/250000)⟩⟩, ⟨.polynomial 91, [37, 71, 13], ⟨145, true, (334379/1000000)⟩⟩]
def state18 : List Endpoint := [⟨145, true, (334379/1000000)⟩, ⟨269, true, (84569/250000)⟩, ⟨278, true, (366507/1000000)⟩, ⟨247, true, (185829/500000)⟩, ⟨124, true, (232291/500000)⟩, ⟨239, true, (392451/1000000)⟩, ⟨69, false, (9788/15625)⟩, ⟨69, true, (71339/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [72, 26, 50], ⟨149, true, (358191/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (665621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [68, 88, 96, 12, 46, 27, 74], ⟨167, true, (10601/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 22, 95, 25, 96, 81, 77], ⟨478, true, (25399/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 42, 96, 19, 94, 3, 74], ⟨179, true, (128743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [68, 54, 45, 97, 32, 93], ⟨79, true, (937/8000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 74, 95, 51, 14, 6, 80], ⟨456, true, (32553/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 74, 1, 48, 15, 0, 80], ⟨457, true, (38517/250000)⟩⟩]
def state19 : List Endpoint := [⟨457, true, (38517/250000)⟩, ⟨456, true, (32553/200000)⟩, ⟨79, true, (937/8000)⟩, ⟨179, true, (128743/1000000)⟩, ⟨478, true, (25399/200000)⟩, ⟨167, true, (10601/100000)⟩, ⟨134, false, (665621/1000000)⟩, ⟨149, true, (358191/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 75, 2, 49, 99, 37, 38], ⟨578, true, (101437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [45, 48, 98, 50, 100, 0], ⟨568, true, (150869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 21, 17, 99, 106, 97, 15], ⟨236, true, (124773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [72, 34, 5, 51, 107, 98, 16], ⟨237, true, (213463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 59, 29, 98, 99, 90, 45], ⟨368, true, (127641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [64, 60, 30, 99, 95, 86, 82], ⟨569, true, (1059/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [73, 60, 15, 100, 42, 94], ⟨268, true, (115359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [74, 61, 16, 101, 74], ⟨469, false, (445219/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, false, (445219/1000000)⟩, ⟨268, true, (115359/1000000)⟩, ⟨569, true, (1059/8000)⟩, ⟨368, true, (127641/1000000)⟩, ⟨237, true, (213463/1000000)⟩, ⟨236, true, (124773/1000000)⟩, ⟨568, true, (150869/1000000)⟩, ⟨578, true, (101437/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [75, 62, 17, 102, 73, 69], ⟨169, false, (508729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [75, 85, 2, 37, 20, 89, 13], ⟨467, true, (66209/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 86, 3, 38, 103, 17, 49], ⟨469, true, (207713/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [53, 86, 100, 36, 104, 0], ⟨479, true, (143633/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [76, 31, 21, 5, 115, 55, 110], ⟨16, true, (97171/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [77, 44, 102, 23, 116, 56, 111], ⟨17, true, (120861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [64, 4, 99, 38, 118, 31, 65], ⟨26, true, (142883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [77, 37, 95, 15, 32, 60, 118], ⟨27, true, (17671/100000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (17671/100000)⟩, ⟨26, true, (142883/1000000)⟩, ⟨17, true, (120861/1000000)⟩, ⟨16, true, (97171/500000)⟩, ⟨479, true, (143633/1000000)⟩, ⟨469, true, (207713/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨169, false, (508729/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨27, true, (17671/100000)⟩, ⟨26, true, (142883/1000000)⟩, ⟨17, true, (120861/1000000)⟩, ⟨16, true, (97171/500000)⟩, ⟨479, true, (143633/1000000)⟩, ⟨469, true, (207713/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨169, false, (508729/1000000)⟩, ⟨469, false, (445219/1000000)⟩, ⟨268, true, (115359/1000000)⟩, ⟨569, true, (1059/8000)⟩, ⟨368, true, (127641/1000000)⟩, ⟨237, true, (213463/1000000)⟩, ⟨236, true, (124773/1000000)⟩, ⟨568, true, (150869/1000000)⟩, ⟨578, true, (101437/500000)⟩, ⟨456, true, (32553/200000)⟩, ⟨79, true, (937/8000)⟩, ⟨179, true, (128743/1000000)⟩, ⟨478, true, (25399/200000)⟩, ⟨167, true, (10601/100000)⟩, ⟨134, false, (665621/1000000)⟩, ⟨145, true, (334379/1000000)⟩, ⟨269, true, (84569/250000)⟩, ⟨124, true, (232291/500000)⟩, ⟨69, false, (9788/15625)⟩, ⟨69, true, (71339/200000)⟩, ⟨689, true, (157063/1000000)⟩, ⟨178, true, (150043/1000000)⟩, ⟨146, true, (163831/1000000)⟩, ⟨157, true, (101463/1000000)⟩, ⟨47, true, (183571/1000000)⟩, ⟨346, true, (24631/250000)⟩, ⟨267, true, (38069/250000)⟩, ⟨136, true, (129413/1000000)⟩, ⟨789, true, (74973/500000)⟩, ⟨137, true, (17167/100000)⟩, ⟨59, true, (21621/200000)⟩, ⟨248, true, (27027/250000)⟩, ⟨18, true, (5556/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 28, 30, 31, 35, 36, 37, 38, 39, 40, 41, 45, 47, 48, 51, 52, 59, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [42, 18, 4, 60, 82, 3, 26], ⟨67, true, (16271/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 19, 5, 61, 82, 40, 77], ⟨78, true, (367467/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 20, 6, 62, 61, 58, 29], ⟨678, true, (103627/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 58, 21, 23, 25, 19, 64], ⟨457, true, (154781/1000000)⟩⟩, ⟨.polynomial 57, [5, 86, 78], ⟨24, true, (328883/1000000)⟩⟩, ⟨.polynomial 58, [5, 85, 76], ⟨25, true, (36271/100000)⟩⟩, ⟨.polynomial 59, [37, 23, 10], ⟨49, true, (444329/1000000)⟩⟩, ⟨.polynomial 60, [58, 87, 22], ⟨78, false, (580621/1000000)⟩⟩]
def state22 : List Endpoint := [⟨78, false, (580621/1000000)⟩, ⟨49, true, (444329/1000000)⟩, ⟨25, true, (36271/100000)⟩, ⟨24, true, (328883/1000000)⟩, ⟨457, true, (154781/1000000)⟩, ⟨678, true, (103627/1000000)⟩, ⟨78, true, (367467/1000000)⟩, ⟨67, true, (16271/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [11, 85, 64], ⟨18, true, (190171/500000)⟩⟩, ⟨.polynomial 62, [8, 26, 64], ⟨69, true, (74567/200000)⟩⟩, ⟨.polynomial 92, [22, 79, 73], ⟨239, true, (399463/1000000)⟩⟩, ⟨.polynomial 63, [85, 44, 17], ⟨247, true, (188847/500000)⟩⟩, ⟨.polynomial 64, [59, 86, 17], ⟨269, false, (287891/500000)⟩⟩, ⟨.polynomial 65, [85, 22, 27], ⟨258, true, (89807/250000)⟩⟩, ⟨.polynomial 66, [46, 79, 20], ⟨347, true, (161971/500000)⟩⟩, ⟨.polynomial 67, [47, 79, 20], ⟨349, true, (399237/1000000)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (399237/1000000)⟩, ⟨347, true, (161971/500000)⟩, ⟨258, true, (89807/250000)⟩, ⟨269, false, (287891/500000)⟩, ⟨247, true, (188847/500000)⟩, ⟨239, true, (399463/1000000)⟩, ⟨69, true, (74567/200000)⟩, ⟨18, true, (190171/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 93, [50, 27, 72], ⟨138, true, (175027/500000)⟩⟩, ⟨.polynomial 68, [53, 80, 35], ⟨139, true, (393413/1000000)⟩⟩, ⟨.polynomial 69, [83, 29, 15], ⟨378, true, (81067/250000)⟩⟩, ⟨.polynomial 70, [30, 83, 46], ⟨389, true, (47213/125000)⟩⟩, ⟨.polynomial 1, [80, 24, 38], ⟨149, true, (5709/15625)⟩⟩, ⟨.polynomial 71, [51, 36, 49], ⟨158, true, (22719/50000)⟩⟩, ⟨.polynomial 72, [42, 40, 77], ⟨169, true, (327753/1000000)⟩⟩, ⟨.polynomial 73, [51, 41, 58], ⟨189, true, (107183/250000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (107183/250000)⟩, ⟨169, true, (327753/1000000)⟩, ⟨158, true, (22719/50000)⟩, ⟨149, true, (5709/15625)⟩, ⟨389, true, (47213/125000)⟩, ⟨378, true, (81067/250000)⟩, ⟨139, true, (393413/1000000)⟩, ⟨138, true, (175027/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 4, [103, 102, 61, 15, 73], ⟨15, true, (120547/1000000)⟩⟩, ⟨.polynomial 5, [105, 101, 62, 23, 76], ⟨79, true, (118959/1000000)⟩⟩, ⟨.polynomial 74, [101, 99, 15, 64, 71], ⟨234, true, (61453/500000)⟩⟩, ⟨.polynomial 75, [65, 88, 100, 89, 75], ⟨489, true, (10811/100000)⟩⟩, ⟨.polynomial 10, [107, 89, 65, 90, 80], ⟨589, true, (108109/1000000)⟩⟩, ⟨.polynomial 76, [111, 52, 19, 103, 37], ⟨26, true, (148541/1000000)⟩⟩, ⟨.polynomial 77, [111, 8, 21, 92, 81], ⟨148, true, (184991/1000000)⟩⟩, ⟨.polynomial 78, [110, 28, 108, 46, 23], ⟨568, true, (156357/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (156357/1000000)⟩, ⟨148, true, (184991/1000000)⟩, ⟨26, true, (148541/1000000)⟩, ⟨589, true, (108109/1000000)⟩, ⟨489, true, (10811/100000)⟩, ⟨234, true, (61453/500000)⟩, ⟨79, true, (118959/1000000)⟩, ⟨15, true, (120547/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [107, 4, 100, 98, 76], ⟨248, true, (10811/100000)⟩⟩, ⟨.polynomial 17, [111, 4, 109, 91, 74], ⟨59, true, (10811/100000)⟩⟩, ⟨.polynomial 80, [107, 89, 103, 39, 21], ⟨479, true, (36411/250000)⟩⟩, ⟨.polynomial 81, [110, 1, 15, 29, 24, 114, 80], ⟨35, true, (484063/1000000)⟩⟩, ⟨.polynomial 82, [60, 116, 96, 30, 24, 11, 88], ⟨127, true, (177489/1000000)⟩⟩, ⟨.polynomial 20, [104, 117, 97, 1, 22, 12, 89], ⟨137, true, (179629/1000000)⟩⟩, ⟨.polynomial 21, [19, 4, 18, 118, 101, 117, 91], ⟨789, true, (153709/1000000)⟩⟩, ⟨.polynomial 83, [114, 13, 19, 39, 28, 37, 84], ⟨37, true, (64061/250000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (64061/250000)⟩, ⟨789, true, (153709/1000000)⟩, ⟨137, true, (179629/1000000)⟩, ⟨127, true, (177489/1000000)⟩, ⟨35, true, (484063/1000000)⟩, ⟨479, true, (36411/250000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨37, true, (64061/250000)⟩, ⟨789, true, (153709/1000000)⟩, ⟨137, true, (179629/1000000)⟩, ⟨127, true, (177489/1000000)⟩, ⟨479, true, (36411/250000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩, ⟨568, true, (156357/1000000)⟩, ⟨148, true, (184991/1000000)⟩, ⟨26, true, (148541/1000000)⟩, ⟨589, true, (108109/1000000)⟩, ⟨489, true, (10811/100000)⟩, ⟨234, true, (61453/500000)⟩, ⟨79, true, (118959/1000000)⟩, ⟨189, true, (107183/250000)⟩, ⟨169, true, (327753/1000000)⟩, ⟨149, true, (5709/15625)⟩, ⟨389, true, (47213/125000)⟩, ⟨378, true, (81067/250000)⟩, ⟨139, true, (393413/1000000)⟩, ⟨138, true, (175027/500000)⟩, ⟨349, true, (399237/1000000)⟩, ⟨258, true, (89807/250000)⟩, ⟨269, false, (287891/500000)⟩, ⟨239, true, (399463/1000000)⟩, ⟨18, true, (190171/500000)⟩, ⟨49, true, (444329/1000000)⟩, ⟨25, true, (36271/100000)⟩, ⟨24, true, (328883/1000000)⟩, ⟨457, true, (154781/1000000)⟩, ⟨678, true, (103627/1000000)⟩, ⟨78, true, (367467/1000000)⟩, ⟨67, true, (16271/100000)⟩, ⟨17, true, (120861/1000000)⟩, ⟨16, true, (97171/500000)⟩, ⟨469, true, (207713/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨268, true, (115359/1000000)⟩, ⟨569, true, (1059/8000)⟩, ⟨368, true, (127641/1000000)⟩, ⟨237, true, (213463/1000000)⟩, ⟨236, true, (124773/1000000)⟩, ⟨578, true, (101437/500000)⟩, ⟨179, true, (128743/1000000)⟩, ⟨478, true, (25399/200000)⟩, ⟨134, false, (665621/1000000)⟩, ⟨269, true, (84569/250000)⟩, ⟨69, false, (9788/15625)⟩, ⟨146, true, (163831/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 46, 49, 50, 51, 52, 53, 55, 58, 59, 61, 63, 65, 69, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 94, [25, 81, 14, 28, 86, 6, 57], ⟨124, true, (473493/1000000)⟩⟩, ⟨.polynomial 84, [16, 13, 73, 0, 20, 83, 56], ⟨136, true, (137941/1000000)⟩⟩, ⟨.polynomial 85, [27, 48, 16, 11, 88, 39, 59], ⟨126, true, (28961/125000)⟩⟩, ⟨.polynomial 95, [11, 44, 23, 85, 77, 0, 48], ⟨268, true, (115957/1000000)⟩⟩, ⟨.polynomial 25, [26, 75, 14, 44, 82, 22, 57], ⟨357, true, (167663/1000000)⟩⟩, ⟨.polynomial 29, [76, 4, 82, 80, 29, 73, 56], ⟨237, true, (53987/250000)⟩⟩, ⟨.polynomial 30, [69, 5, 83, 54, 52, 74, 57], ⟨267, true, (32369/200000)⟩⟩, ⟨.polynomial 86, [90, 42, 24, 89, 31, 74, 60], ⟨346, true, (209/2000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (209/2000)⟩, ⟨267, true, (32369/200000)⟩, ⟨237, true, (53987/250000)⟩, ⟨357, true, (167663/1000000)⟩, ⟨268, true, (115957/1000000)⟩, ⟨126, true, (28961/125000)⟩, ⟨136, true, (137941/1000000)⟩, ⟨124, true, (473493/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [33, 12, 92, 76, 94, 52, 58], ⟨47, true, (190937/1000000)⟩⟩, ⟨.polynomial 87, [34, 74, 23, 97, 95, 51, 66], ⟨157, true, (26843/250000)⟩⟩, ⟨.polynomial 88, [99, 25, 21, 44, 36, 74, 67], ⟨146, true, (43861/250000)⟩⟩, ⟨.polynomial 32, [81, 44, 98, 79, 100, 1, 71], ⟨178, true, (38311/250000)⟩⟩, ⟨.polynomial 89, [28, 51, 31, 79, 33, 76, 57], ⟨689, true, (180813/1000000)⟩⟩, ⟨.polynomial 36, [101, 0, 44, 51, 100, 76, 60], ⟨578, true, (103763/500000)⟩⟩, ⟨.polynomial 38, [23, 104, 96], ⟨24, true, (334541/1000000)⟩⟩, ⟨.polynomial 40, [15, 103, 10], ⟨35, true, (516907/1000000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (516907/1000000)⟩, ⟨24, true, (334541/1000000)⟩, ⟨578, true, (103763/500000)⟩, ⟨689, true, (180813/1000000)⟩, ⟨178, true, (38311/250000)⟩, ⟨146, true, (43861/250000)⟩, ⟨157, true, (26843/250000)⟩, ⟨47, true, (190937/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [7, 104, 45], ⟨45, true, (219359/500000)⟩⟩, ⟨.polynomial 96, [105, 76, 3], ⟨78, false, (575969/1000000)⟩⟩, ⟨.polynomial 46, [50, 31, 81], ⟨69, true, (374669/1000000)⟩⟩, ⟨.polynomial 47, [104, 76, 6], ⟨69, false, (301341/500000)⟩⟩, ⟨.polynomial 48, [14, 97, 91], ⟨239, true, (100487/250000)⟩⟩, ⟨.polynomial 90, [103, 18, 10], ⟨124, true, (125033/250000)⟩⟩, ⟨.polynomial 49, [104, 15, 58], ⟨247, true, (387263/1000000)⟩⟩, ⟨.polynomial 50, [16, 19, 53], ⟨278, true, (381429/1000000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (381429/1000000)⟩, ⟨247, true, (387263/1000000)⟩, ⟨124, true, (125033/250000)⟩, ⟨239, true, (100487/250000)⟩, ⟨69, false, (301341/500000)⟩, ⟨69, true, (374669/1000000)⟩, ⟨78, false, (575969/1000000)⟩, ⟨45, true, (219359/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [17, 101, 87], ⟨269, true, (69569/200000)⟩⟩, ⟨.polynomial 97, [102, 78, 26], ⟨278, false, (314893/500000)⟩⟩, ⟨.polynomial 91, [55, 94, 16], ⟨145, true, (355153/1000000)⟩⟩, ⟨.polynomial 52, [95, 31, 70], ⟨149, true, (367387/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (644847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [91, 111, 119, 38, 62, 32, 97], ⟨167, true, (54071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [91, 25, 118, 30, 119, 104, 100], ⟨478, true, (128579/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [91, 60, 119, 22, 117, 3, 97], ⟨179, true, (64991/500000)⟩⟩]
def state30 : List Endpoint := [⟨179, true, (64991/500000)⟩, ⟨478, true, (128579/1000000)⟩, ⟨167, true, (54071/500000)⟩, ⟨134, false, (644847/1000000)⟩, ⟨149, true, (367387/1000000)⟩, ⟨145, true, (355153/1000000)⟩, ⟨278, false, (314893/500000)⟩, ⟨269, true, (69569/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨179, true, (64991/500000)⟩, ⟨478, true, (128579/1000000)⟩, ⟨167, true, (54071/500000)⟩, ⟨134, false, (644847/1000000)⟩, ⟨149, true, (367387/1000000)⟩, ⟨145, true, (355153/1000000)⟩, ⟨278, false, (314893/500000)⟩, ⟨269, true, (69569/200000)⟩, ⟨278, true, (381429/1000000)⟩, ⟨247, true, (387263/1000000)⟩, ⟨124, true, (125033/250000)⟩, ⟨239, true, (100487/250000)⟩, ⟨69, false, (301341/500000)⟩, ⟨69, true, (374669/1000000)⟩, ⟨78, false, (575969/1000000)⟩, ⟨45, true, (219359/500000)⟩, ⟨35, true, (516907/1000000)⟩, ⟨24, true, (334541/1000000)⟩, ⟨578, true, (103763/500000)⟩, ⟨689, true, (180813/1000000)⟩, ⟨178, true, (38311/250000)⟩, ⟨146, true, (43861/250000)⟩, ⟨157, true, (26843/250000)⟩, ⟨47, true, (190937/1000000)⟩, ⟨346, true, (209/2000)⟩, ⟨267, true, (32369/200000)⟩, ⟨126, true, (28961/125000)⟩, ⟨136, true, (137941/1000000)⟩, ⟨789, true, (153709/1000000)⟩, ⟨137, true, (179629/1000000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩, ⟨568, true, (156357/1000000)⟩, ⟨589, true, (108109/1000000)⟩, ⟨489, true, (10811/100000)⟩, ⟨378, true, (81067/250000)⟩, ⟨269, false, (287891/500000)⟩, ⟨18, true, (190171/500000)⟩, ⟨25, true, (36271/100000)⟩, ⟨678, true, (103627/1000000)⟩, ⟨78, true, (367467/1000000)⟩, ⟨67, true, (16271/100000)⟩, ⟨16, true, (97171/500000)⟩, ⟨469, true, (207713/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨145, false, (143376897/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 33, 34, 37, 38, 39, 42, 43, 50, 55, 57, 59, 62, 63, 64, 66, 67, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [55, 18, 40, 84, 30, 80], ⟨79, true, (118961/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 61, 82, 43, 16, 6, 67], ⟨456, true, (42019/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [14, 61, 1, 43, 17, 0, 67], ⟨457, true, (80583/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [15, 62, 2, 44, 86, 35, 36], ⟨578, true, (208041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [18, 43, 85, 45, 87, 0], ⟨568, true, (79227/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [58, 24, 18, 86, 60, 35], ⟨56, false, (591211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 25, 19, 87, 94, 85, 17], ⟨236, true, (6289/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 35, 6, 47, 95, 86, 18], ⟨237, true, (8901/40000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (8901/40000)⟩, ⟨236, true, (6289/50000)⟩, ⟨56, false, (591211/1000000)⟩, ⟨568, true, (79227/500000)⟩, ⟨578, true, (208041/1000000)⟩, ⟨457, true, (80583/500000)⟩, ⟨456, true, (42019/250000)⟩, ⟨79, true, (118961/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [53, 52, 33, 86, 87, 78, 43], ⟨368, true, (64513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [54, 53, 34, 87, 83, 74, 70], ⟨569, true, (26851/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [61, 53, 17, 88, 41, 82], ⟨268, true, (116541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [62, 54, 18, 89, 62], ⟨469, false, (8713/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 72, 1, 38, 21, 76, 13], ⟨467, true, (33891/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [63, 73, 2, 39, 90, 17, 47], ⟨469, true, (209357/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [50, 73, 87, 39, 91, 0], ⟨479, true, (145909/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [21, 54, 4, 40, 92, 0, 49], ⟨469, true, (52877/250000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (52877/250000)⟩, ⟨479, true, (145909/1000000)⟩, ⟨469, true, (209357/1000000)⟩, ⟨467, true, (33891/250000)⟩, ⟨469, false, (8713/20000)⟩, ⟨268, true, (116541/1000000)⟩, ⟨569, true, (26851/200000)⟩, ⟨368, true, (64513/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 35, 23, 5, 103, 53, 98], ⟨16, true, (103517/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [66, 45, 90, 25, 104, 54, 99], ⟨17, true, (3859/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [66, 40, 82, 15, 35, 56, 105], ⟨27, true, (182313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [67, 41, 83, 16, 104, 102, 56], ⟨78, true, (187579/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [67, 20, 5, 84, 106, 3, 33], ⟨67, true, (84703/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 21, 6, 85, 84, 81, 40], ⟨678, true, (107567/1000000)⟩⟩, ⟨.polynomial 58, [3, 106, 97], ⟨25, true, (368313/1000000)⟩⟩, ⟨.polynomial 59, [46, 22, 8], ⟨49, true, (455807/1000000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (455807/1000000)⟩, ⟨25, true, (368313/1000000)⟩, ⟨678, true, (107567/1000000)⟩, ⟨67, true, (84703/500000)⟩, ⟨78, true, (187579/500000)⟩, ⟨27, true, (182313/1000000)⟩, ⟨17, true, (3859/31250)⟩, ⟨16, true, (103517/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [79, 108, 4], ⟨578, false, (408337/1000000)⟩⟩, ⟨.polynomial 61, [8, 106, 85], ⟨18, true, (196517/500000)⟩⟩, ⟨.polynomial 62, [5, 25, 85], ⟨69, true, (381367/1000000)⟩⟩, ⟨.polynomial 92, [19, 100, 94], ⟨239, true, (16341/40000)⟩⟩, ⟨.polynomial 63, [106, 53, 15], ⟨247, true, (390409/1000000)⟩⟩, ⟨.polynomial 64, [80, 107, 13], ⟨269, false, (571987/1000000)⟩⟩, ⟨.polynomial 65, [106, 19, 25], ⟨258, true, (73599/200000)⟩⟩, ⟨.polynomial 66, [55, 100, 18], ⟨347, true, (41633/125000)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (41633/125000)⟩, ⟨258, true, (73599/200000)⟩, ⟨269, false, (571987/1000000)⟩, ⟨247, true, (390409/1000000)⟩, ⟨239, true, (16341/40000)⟩, ⟨69, true, (381367/1000000)⟩, ⟨18, true, (196517/500000)⟩, ⟨578, false, (408337/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [56, 100, 16], ⟨349, true, (25563/62500)⟩⟩, ⟨.polynomial 93, [60, 24, 93], ⟨138, true, (359967/1000000)⟩⟩, ⟨.polynomial 68, [63, 101, 34], ⟨139, true, (402611/1000000)⟩⟩, ⟨.polynomial 69, [104, 26, 13], ⟨378, true, (329593/1000000)⟩⟩, ⟨.polynomial 70, [27, 104, 55], ⟨389, true, (402839/1000000)⟩⟩, ⟨.polynomial 98, [34, 101, 59], ⟨145, true, (180769/500000)⟩⟩, ⟨.polynomial 1, [102, 23, 38], ⟨149, true, (368891/1000000)⟩⟩, ⟨.polynomial 71, [61, 35, 59], ⟨158, true, (468657/1000000)⟩⟩]
def state35 : List Endpoint := [⟨158, true, (468657/1000000)⟩, ⟨149, true, (368891/1000000)⟩, ⟨145, true, (180769/500000)⟩, ⟨389, true, (402839/1000000)⟩, ⟨378, true, (329593/1000000)⟩, ⟨139, true, (402611/1000000)⟩, ⟨138, true, (359967/1000000)⟩, ⟨349, true, (25563/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨158, true, (468657/1000000)⟩, ⟨149, true, (368891/1000000)⟩, ⟨145, true, (180769/500000)⟩, ⟨389, true, (402839/1000000)⟩, ⟨378, true, (329593/1000000)⟩, ⟨139, true, (402611/1000000)⟩, ⟨138, true, (359967/1000000)⟩, ⟨349, true, (25563/62500)⟩, ⟨347, true, (41633/125000)⟩, ⟨258, true, (73599/200000)⟩, ⟨269, false, (571987/1000000)⟩, ⟨247, true, (390409/1000000)⟩, ⟨239, true, (16341/40000)⟩, ⟨69, true, (381367/1000000)⟩, ⟨18, true, (196517/500000)⟩, ⟨578, false, (408337/1000000)⟩, ⟨49, true, (455807/1000000)⟩, ⟨25, true, (368313/1000000)⟩, ⟨678, true, (107567/1000000)⟩, ⟨67, true, (84703/500000)⟩, ⟨78, true, (187579/500000)⟩, ⟨27, true, (182313/1000000)⟩, ⟨17, true, (3859/31250)⟩, ⟨16, true, (103517/500000)⟩, ⟨469, true, (52877/250000)⟩, ⟨467, true, (33891/250000)⟩, ⟨469, false, (8713/20000)⟩, ⟨268, true, (116541/1000000)⟩, ⟨569, true, (26851/200000)⟩, ⟨368, true, (64513/500000)⟩, ⟨237, true, (8901/40000)⟩, ⟨236, true, (6289/50000)⟩, ⟨56, false, (591211/1000000)⟩, ⟨578, true, (208041/1000000)⟩, ⟨457, true, (80583/500000)⟩, ⟨179, true, (64991/500000)⟩, ⟨478, true, (128579/1000000)⟩, ⟨167, true, (54071/500000)⟩, ⟨134, false, (644847/1000000)⟩, ⟨278, false, (314893/500000)⟩, ⟨269, true, (69569/200000)⟩, ⟨124, true, (125033/250000)⟩, ⟨69, false, (301341/500000)⟩, ⟨35, true, (516907/1000000)⟩, ⟨689, true, (180813/1000000)⟩, ⟨178, true, (38311/250000)⟩, ⟨146, true, (43861/250000)⟩, ⟨789, true, (153709/1000000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩, ⟨489, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107623103/251000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 40, 41, 42, 43, 46, 47, 50, 52, 56, 59, 60, 61, 68, 70, 71, 74, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 72, [37, 35, 64], ⟨169, true, (82781/250000)⟩⟩, ⟨.polynomial 73, [46, 36, 48], ⟨189, true, (87387/200000)⟩⟩, ⟨.polynomial 4, [90, 89, 50, 16, 60], ⟨15, true, (61057/500000)⟩⟩, ⟨.polynomial 74, [87, 85, 15, 52, 57], ⟨234, true, (4961/40000)⟩⟩, ⟨.polynomial 10, [92, 74, 52, 75, 65], ⟨589, true, (10811/100000)⟩⟩, ⟨.polynomial 76, [96, 45, 18, 88, 31], ⟨26, true, (155667/1000000)⟩⟩, ⟨.polynomial 99, [95, 53, 26, 72, 21], ⟨79, true, (120451/1000000)⟩⟩, ⟨.polynomial 77, [97, 7, 21, 78, 67], ⟨148, true, (95441/500000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (95441/500000)⟩, ⟨79, true, (120451/1000000)⟩, ⟨26, true, (155667/1000000)⟩, ⟨589, true, (10811/100000)⟩, ⟨234, true, (4961/40000)⟩, ⟨15, true, (61057/500000)⟩, ⟨189, true, (87387/200000)⟩, ⟨169, true, (82781/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [90, 72, 86, 32, 18], ⟨479, true, (147227/1000000)⟩⟩, ⟨.polynomial 82, [50, 98, 78, 26, 20, 6, 70], ⟨127, true, (5817/31250)⟩⟩, ⟨.polynomial 20, [86, 99, 79, 53, 18, 7, 71], ⟨137, true, (93203/500000)⟩⟩, ⟨.polynomial 100, [29, 59, 55, 100, 75, 99, 43], ⟨789, true, (157281/1000000)⟩⟩, ⟨.polynomial 83, [96, 5, 15, 33, 24, 32, 66], ⟨37, true, (271429/1000000)⟩⟩, ⟨.polynomial 84, [12, 9, 86, 54, 18, 96, 69], ⟨136, true, (142639/1000000)⟩⟩, ⟨.polynomial 85, [28, 54, 12, 8, 101, 41, 72], ⟨126, true, (49189/200000)⟩⟩, ⟨.polynomial 95, [7, 46, 21, 98, 90, 0, 53], ⟨268, true, (124617/1000000)⟩⟩]
def state37 : List Endpoint := [⟨268, true, (124617/1000000)⟩, ⟨126, true, (49189/200000)⟩, ⟨136, true, (142639/1000000)⟩, ⟨37, true, (271429/1000000)⟩, ⟨789, true, (157281/1000000)⟩, ⟨137, true, (93203/500000)⟩, ⟨127, true, (5817/31250)⟩, ⟨479, true, (147227/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [25, 88, 11, 46, 95, 20, 70], ⟨357, true, (85703/500000)⟩⟩, ⟨.polynomial 30, [81, 58, 95, 63, 57, 86, 70], ⟨267, true, (84889/500000)⟩⟩, ⟨.polynomial 101, [82, 20, 84, 64, 46, 87, 71], ⟨567, true, (111353/1000000)⟩⟩, ⟨.polynomial 86, [103, 43, 22, 102, 31, 87, 73], ⟨346, true, (108531/1000000)⟩⟩, ⟨.polynomial 31, [34, 11, 105, 89, 107, 56, 72], ⟨47, true, (194731/1000000)⟩⟩, ⟨.polynomial 87, [35, 87, 19, 110, 108, 54, 79], ⟨157, true, (110137/1000000)⟩⟩, ⟨.polynomial 88, [112, 21, 72, 45, 38, 87, 80], ⟨146, true, (1793/10000)⟩⟩, ⟨.polynomial 32, [94, 45, 111, 92, 113, 1, 84], ⟨178, true, (38679/250000)⟩⟩]
def state38 : List Endpoint := [⟨178, true, (38679/250000)⟩, ⟨146, true, (1793/10000)⟩, ⟨157, true, (110137/1000000)⟩, ⟨47, true, (194731/1000000)⟩, ⟨346, true, (108531/1000000)⟩, ⟨567, true, (111353/1000000)⟩, ⟨267, true, (84889/500000)⟩, ⟨357, true, (85703/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨178, true, (38679/250000)⟩, ⟨146, true, (1793/10000)⟩, ⟨157, true, (110137/1000000)⟩, ⟨47, true, (194731/1000000)⟩, ⟨346, true, (108531/1000000)⟩, ⟨567, true, (111353/1000000)⟩, ⟨267, true, (84889/500000)⟩, ⟨357, true, (85703/500000)⟩, ⟨268, true, (124617/1000000)⟩, ⟨126, true, (49189/200000)⟩, ⟨136, true, (142639/1000000)⟩, ⟨37, true, (271429/1000000)⟩, ⟨789, true, (157281/1000000)⟩, ⟨137, true, (93203/500000)⟩, ⟨127, true, (5817/31250)⟩, ⟨148, true, (95441/500000)⟩, ⟨79, true, (120451/1000000)⟩, ⟨26, true, (155667/1000000)⟩, ⟨169, true, (82781/250000)⟩, ⟨149, true, (368891/1000000)⟩, ⟨378, true, (329593/1000000)⟩, ⟨139, true, (402611/1000000)⟩, ⟨349, true, (25563/62500)⟩, ⟨239, true, (16341/40000)⟩, ⟨18, true, (196517/500000)⟩, ⟨25, true, (368313/1000000)⟩, ⟨678, true, (107567/1000000)⟩, ⟨67, true, (84703/500000)⟩, ⟨78, true, (187579/500000)⟩, ⟨17, true, (3859/31250)⟩, ⟨16, true, (103517/500000)⟩, ⟨467, true, (33891/250000)⟩, ⟨569, true, (26851/200000)⟩, ⟨368, true, (64513/500000)⟩, ⟨56, false, (591211/1000000)⟩, ⟨457, true, (80583/500000)⟩, ⟨478, true, (128579/1000000)⟩, ⟨134, false, (644847/1000000)⟩, ⟨278, false, (314893/500000)⟩, ⟨269, true, (69569/200000)⟩, ⟨69, false, (301341/500000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩, ⟨489, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 23, 25, 28, 29, 31, 36, 38, 41, 42, 43, 44, 46, 47, 49, 52, 53, 56, 58, 60, 62, 63, 64, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 89, [19, 33, 21, 61, 22, 58, 37], ⟨689, true, (95431/500000)⟩⟩, ⟨.polynomial 36, [82, 0, 29, 33, 81, 58, 41], ⟨578, true, (110057/500000)⟩⟩, ⟨.polynomial 102, [77, 14, 41, 38, 76, 28, 40], ⟨469, true, (212777/1000000)⟩⟩, ⟨.polynomial 38, [20, 86, 78], ⟨24, true, (341667/1000000)⟩⟩, ⟨.polynomial 40, [15, 85, 11], ⟨35, true, (107167/200000)⟩⟩, ⟨.polynomial 41, [8, 86, 40], ⟨45, true, (448897/1000000)⟩⟩, ⟨.polynomial 43, [87, 33, 11], ⟨56, true, (373759/1000000)⟩⟩, ⟨.polynomial 96, [88, 60, 5], ⟨78, false, (563381/1000000)⟩⟩]
def state39 : List Endpoint := [⟨78, false, (563381/1000000)⟩, ⟨56, true, (373759/1000000)⟩, ⟨45, true, (448897/1000000)⟩, ⟨35, true, (107167/200000)⟩, ⟨24, true, (341667/1000000)⟩, ⟨469, true, (212777/1000000)⟩, ⟨578, true, (110057/500000)⟩, ⟨689, true, (95431/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [35, 24, 65], ⟨69, true, (382857/1000000)⟩⟩, ⟨.polynomial 47, [87, 60, 8], ⟨69, false, (592633/1000000)⟩⟩, ⟨.polynomial 90, [85, 19, 11], ⟨124, true, (103649/200000)⟩⟩, ⟨.polynomial 49, [86, 17, 42], ⟨247, true, (199171/500000)⟩⟩, ⟨.polynomial 50, [18, 20, 38], ⟨278, true, (200981/500000)⟩⟩, ⟨.polynomial 51, [19, 83, 70], ⟨269, true, (177889/500000)⟩⟩, ⟨.polynomial 103, [22, 61, 13], ⟨269, false, (70127/125000)⟩⟩, ⟨.polynomial 97, [85, 62, 27], ⟨278, false, (313107/500000)⟩⟩]
def state40 : List Endpoint := [⟨278, false, (313107/500000)⟩, ⟨269, false, (70127/125000)⟩, ⟨269, true, (177889/500000)⟩, ⟨278, true, (200981/500000)⟩, ⟨247, true, (199171/500000)⟩, ⟨124, true, (103649/200000)⟩, ⟨69, false, (592633/1000000)⟩, ⟨69, true, (382857/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 104, [20, 26, 17], ⟨134, true, (43047/100000)⟩⟩, ⟨.polynomial 91, [52, 79, 19], ⟨145, true, (364303/1000000)⟩⟩, ⟨.polynomial 53, [20, 16, 18], ⟨158, true, (484967/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (635697/1000000)⟩⟩, ⟨.polynomial 56, [3], ⟨145, false, (56953/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [77, 96, 104, 38, 50, 35, 83], ⟨167, true, (109663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 29, 103, 33, 104, 90, 86], ⟨478, true, (129373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 28, 50, 104, 102, 83, 41], ⟨179, true, (130457/1000000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (130457/1000000)⟩, ⟨478, true, (129373/1000000)⟩, ⟨167, true, (109663/1000000)⟩, ⟨145, false, (56953/100000)⟩, ⟨134, false, (635697/1000000)⟩, ⟨158, true, (484967/1000000)⟩, ⟨145, true, (364303/1000000)⟩, ⟨134, true, (43047/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 82, 102, 54, 18, 6, 88], ⟨456, true, (5327/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [15, 82, 41, 52, 19, 0, 88], ⟨457, true, (82297/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [18, 52, 104, 53, 20, 0, 90], ⟨456, true, (17277/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [19, 53, 105, 54, 107, 25], ⟨568, true, (168841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [79, 27, 19, 106, 81, 69], ⟨56, false, (290581/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 28, 20, 107, 114, 105, 52], ⟨236, true, (63239/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [81, 42, 46, 58, 115, 106, 53], ⟨237, true, (228051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [75, 62, 37, 106, 107, 99, 51], ⟨368, true, (2029/15625)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (2029/15625)⟩, ⟨237, true, (228051/1000000)⟩, ⟨236, true, (63239/500000)⟩, ⟨56, false, (290581/500000)⟩, ⟨568, true, (168841/1000000)⟩, ⟨456, true, (17277/100000)⟩, ⟨457, true, (82297/500000)⟩, ⟨456, true, (5327/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [76, 63, 38, 107, 103, 95, 91], ⟨569, true, (33809/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [82, 30, 19, 108, 82], ⟨469, false, (427717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [82, 92, 42, 43, 22, 96, 11], ⟨467, true, (34409/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [20, 92, 105, 41, 109, 32], ⟨479, true, (150317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [20, 62, 44, 42, 110, 0, 79], ⟨469, true, (217149/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [84, 36, 23, 45, 121, 61, 116], ⟨16, true, (107393/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [85, 50, 108, 25, 122, 62, 117], ⟨17, true, (62417/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 41, 101, 13, 35, 64, 123], ⟨27, true, (46511/250000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (46511/250000)⟩, ⟨17, true, (62417/500000)⟩, ⟨16, true, (107393/500000)⟩, ⟨469, true, (217149/1000000)⟩, ⟨479, true, (150317/1000000)⟩, ⟨467, true, (34409/250000)⟩, ⟨469, false, (427717/1000000)⟩, ⟨569, true, (33809/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨27, true, (46511/250000)⟩, ⟨17, true, (62417/500000)⟩, ⟨16, true, (107393/500000)⟩, ⟨469, true, (217149/1000000)⟩, ⟨479, true, (150317/1000000)⟩, ⟨467, true, (34409/250000)⟩, ⟨469, false, (427717/1000000)⟩, ⟨569, true, (33809/250000)⟩, ⟨368, true, (2029/15625)⟩, ⟨237, true, (228051/1000000)⟩, ⟨236, true, (63239/500000)⟩, ⟨56, false, (290581/500000)⟩, ⟨568, true, (168841/1000000)⟩, ⟨456, true, (17277/100000)⟩, ⟨457, true, (82297/500000)⟩, ⟨179, true, (130457/1000000)⟩, ⟨478, true, (129373/1000000)⟩, ⟨167, true, (109663/1000000)⟩, ⟨145, false, (56953/100000)⟩, ⟨134, false, (635697/1000000)⟩, ⟨158, true, (484967/1000000)⟩, ⟨134, true, (43047/100000)⟩, ⟨278, false, (313107/500000)⟩, ⟨269, false, (70127/125000)⟩, ⟨269, true, (177889/500000)⟩, ⟨124, true, (103649/200000)⟩, ⟨69, false, (592633/1000000)⟩, ⟨56, true, (373759/1000000)⟩, ⟨35, true, (107167/200000)⟩, ⟨578, true, (110057/500000)⟩, ⟨689, true, (95431/500000)⟩, ⟨178, true, (38679/250000)⟩, ⟨146, true, (1793/10000)⟩, ⟨157, true, (110137/1000000)⟩, ⟨47, true, (194731/1000000)⟩, ⟨346, true, (108531/1000000)⟩, ⟨267, true, (84889/500000)⟩, ⟨268, true, (124617/1000000)⟩, ⟨136, true, (142639/1000000)⟩, ⟨789, true, (157281/1000000)⟩, ⟨137, true, (93203/500000)⟩, ⟨148, true, (95441/500000)⟩, ⟨79, true, (120451/1000000)⟩, ⟨18, true, (196517/500000)⟩, ⟨59, true, (10811/100000)⟩, ⟨248, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 33, 35, 38, 39, 40, 41, 42, 43, 44, 46, 48, 50, 52, 53, 55, 56, 64, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 33, 63, 14, 84, 27, 2], ⟨67, true, (174041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 34, 64, 15, 84, 82, 44], ⟨78, true, (189861/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [50, 17, 6, 65, 64, 61, 32], ⟨678, true, (54617/500000)⟩⟩, ⟨.polynomial 58, [3, 85, 76], ⟨25, true, (93011/250000)⟩⟩, ⟨.polynomial 59, [38, 46, 8], ⟨49, true, (465499/1000000)⟩⟩, ⟨.polynomial 60, [59, 87, 3], ⟨578, false, (403773/1000000)⟩⟩, ⟨.polynomial 61, [8, 85, 65], ⟨18, true, (200393/500000)⟩⟩, ⟨.polynomial 62, [6, 49, 65], ⟨69, true, (96873/250000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (96873/250000)⟩, ⟨18, true, (200393/500000)⟩, ⟨578, false, (403773/1000000)⟩, ⟨49, true, (465499/1000000)⟩, ⟨25, true, (93011/250000)⟩, ⟨678, true, (54617/500000)⟩, ⟨78, true, (189861/500000)⟩, ⟨67, true, (174041/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 92, [17, 79, 74], ⟨239, true, (414051/1000000)⟩⟩, ⟨.polynomial 63, [85, 45, 14], ⟨247, true, (200207/500000)⟩⟩, ⟨.polynomial 65, [84, 47, 22], ⟨258, true, (193229/500000)⟩⟩, ⟨.polynomial 66, [46, 79, 16], ⟨347, true, (339167/1000000)⟩⟩, ⟨.polynomial 67, [47, 79, 15], ⟨349, true, (10467/25000)⟩⟩, ⟨.polynomial 93, [51, 21, 72], ⟨138, true, (73099/200000)⟩⟩, ⟨.polynomial 68, [54, 80, 29], ⟨139, true, (409863/1000000)⟩⟩, ⟨.polynomial 69, [83, 23, 12], ⟨378, true, (33209/100000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (33209/100000)⟩, ⟨139, true, (409863/1000000)⟩, ⟨138, true, (73099/200000)⟩, ⟨349, true, (10467/25000)⟩, ⟨347, true, (339167/1000000)⟩, ⟨258, true, (193229/500000)⟩, ⟨247, true, (200207/500000)⟩, ⟨239, true, (414051/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 70, [24, 83, 46], ⟨389, true, (206859/500000)⟩⟩, ⟨.polynomial 98, [31, 80, 50], ⟨145, true, (367731/1000000)⟩⟩, ⟨.polynomial 1, [81, 22, 33], ⟨149, true, (186887/500000)⟩⟩, ⟨.polynomial 72, [36, 34, 77], ⟨169, true, (1041/3125)⟩⟩, ⟨.polynomial 73, [51, 35, 59], ⟨189, true, (221227/500000)⟩⟩, ⟨.polynomial 4, [102, 101, 65, 14, 74], ⟨15, true, (12307/100000)⟩⟩, ⟨.polynomial 74, [99, 97, 13, 67, 71], ⟨234, true, (124707/1000000)⟩⟩, ⟨.polynomial 105, [0, 64, 48, 92, 42], ⟨248, true, (113263/1000000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (113263/1000000)⟩, ⟨234, true, (124707/1000000)⟩, ⟨15, true, (12307/100000)⟩, ⟨189, true, (221227/500000)⟩, ⟨169, true, (1041/3125)⟩, ⟨149, true, (186887/500000)⟩, ⟨145, true, (367731/1000000)⟩, ⟨389, true, (206859/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 75, [0, 88, 99, 89, 76], ⟨489, true, (21761/200000)⟩⟩, ⟨.polynomial 76, [109, 49, 17, 101, 31], ⟨26, true, (161611/1000000)⟩⟩, ⟨.polynomial 99, [108, 65, 24, 86, 20], ⟨79, true, (61843/500000)⟩⟩, ⟨.polynomial 77, [110, 47, 20, 92, 81], ⟨148, true, (6153/31250)⟩⟩, ⟨.polynomial 19, [100, 3, 98, 92, 79], ⟨589, true, (10827/100000)⟩⟩, ⟨.polynomial 80, [104, 87, 100, 32, 52], ⟨479, true, (151041/1000000)⟩⟩, ⟨.polynomial 82, [55, 112, 93, 26, 20, 8, 85], ⟨127, true, (95707/500000)⟩⟩, ⟨.polynomial 20, [52, 113, 94, 59, 19, 9, 86], ⟨137, true, (38147/200000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (38147/200000)⟩, ⟨127, true, (95707/500000)⟩, ⟨479, true, (151041/1000000)⟩, ⟨589, true, (10827/100000)⟩, ⟨148, true, (6153/31250)⟩, ⟨79, true, (61843/500000)⟩, ⟨26, true, (161611/1000000)⟩, ⟨489, true, (21761/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 100, [29, 76, 62, 114, 90, 113, 43], ⟨789, true, (161919/1000000)⟩⟩, ⟨.polynomial 83, [110, 6, 16, 33, 24, 31, 82], ⟨37, true, (280317/1000000)⟩⟩, ⟨.polynomial 84, [14, 11, 101, 59, 19, 110, 85], ⟨136, true, (9117/62500)⟩⟩, ⟨.polynomial 85, [28, 59, 14, 9, 115, 72, 88], ⟨126, true, (128743/500000)⟩⟩, ⟨.polynomial 95, [8, 46, 22, 112, 105, 0, 55], ⟨268, true, (65157/500000)⟩⟩, ⟨.polynomial 25, [26, 103, 8, 46, 109, 21, 86], ⟨357, true, (43721/250000)⟩⟩, ⟨.polynomial 30, [96, 63, 109, 70, 62, 101, 86], ⟨267, true, (87369/500000)⟩⟩, ⟨.polynomial 101, [97, 21, 99, 71, 46, 102, 87], ⟨567, true, (113183/1000000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (113183/1000000)⟩, ⟨267, true, (87369/500000)⟩, ⟨357, true, (43721/250000)⟩, ⟨268, true, (65157/500000)⟩, ⟨126, true, (128743/500000)⟩, ⟨136, true, (9117/62500)⟩, ⟨37, true, (280317/1000000)⟩, ⟨789, true, (161919/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨567, true, (113183/1000000)⟩, ⟨267, true, (87369/500000)⟩, ⟨357, true, (43721/250000)⟩, ⟨268, true, (65157/500000)⟩, ⟨126, true, (128743/500000)⟩, ⟨136, true, (9117/62500)⟩, ⟨37, true, (280317/1000000)⟩, ⟨789, true, (161919/1000000)⟩, ⟨137, true, (38147/200000)⟩, ⟨127, true, (95707/500000)⟩, ⟨479, true, (151041/1000000)⟩, ⟨148, true, (6153/31250)⟩, ⟨79, true, (61843/500000)⟩, ⟨26, true, (161611/1000000)⟩, ⟨489, true, (21761/200000)⟩, ⟨248, true, (113263/1000000)⟩, ⟨15, true, (12307/100000)⟩, ⟨189, true, (221227/500000)⟩, ⟨169, true, (1041/3125)⟩, ⟨149, true, (186887/500000)⟩, ⟨389, true, (206859/500000)⟩, ⟨378, true, (33209/100000)⟩, ⟨139, true, (409863/1000000)⟩, ⟨349, true, (10467/25000)⟩, ⟨239, true, (414051/1000000)⟩, ⟨18, true, (200393/500000)⟩, ⟨49, true, (465499/1000000)⟩, ⟨25, true, (93011/250000)⟩, ⟨678, true, (54617/500000)⟩, ⟨78, true, (189861/500000)⟩, ⟨67, true, (174041/1000000)⟩, ⟨17, true, (62417/500000)⟩, ⟨16, true, (107393/500000)⟩, ⟨469, true, (217149/1000000)⟩, ⟨467, true, (34409/250000)⟩, ⟨569, true, (33809/250000)⟩, ⟨368, true, (2029/15625)⟩, ⟨56, false, (290581/500000)⟩, ⟨456, true, (17277/100000)⟩, ⟨457, true, (82297/500000)⟩, ⟨478, true, (129373/1000000)⟩, ⟨134, false, (635697/1000000)⟩, ⟨278, false, (313107/500000)⟩, ⟨269, true, (177889/500000)⟩, ⟨69, false, (592633/1000000)⟩, ⟨578, true, (110057/500000)⟩, ⟨59, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 27, 31, 33, 35, 36, 37, 38, 39, 41, 42, 43, 45, 47, 48, 51, 53, 54, 56, 59, 62, 64, 66, 69, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 86, [77, 33, 20, 76, 24, 63, 50], ⟨346, true, (11087/100000)⟩⟩, ⟨.polynomial 31, [26, 11, 79, 65, 81, 41, 49], ⟨47, true, (49677/250000)⟩⟩, ⟨.polynomial 87, [27, 63, 19, 84, 82, 47, 56], ⟨157, true, (56413/500000)⟩⟩, ⟨.polynomial 88, [86, 21, 17, 35, 29, 63, 57], ⟨146, true, (182091/1000000)⟩⟩, ⟨.polynomial 32, [70, 35, 85, 68, 87, 1, 60], ⟨178, true, (31197/200000)⟩⟩, ⟨.polynomial 89, [24, 41, 27, 68, 28, 65, 46], ⟨689, true, (49391/250000)⟩⟩, ⟨.polynomial 36, [88, 0, 35, 41, 87, 65, 50], ⟨578, true, (226561/1000000)⟩⟩, ⟨.polynomial 102, [83, 14, 50, 47, 82, 35, 49], ⟨469, true, (218607/1000000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (218607/1000000)⟩, ⟨578, true, (226561/1000000)⟩, ⟨689, true, (49391/250000)⟩, ⟨178, true, (31197/200000)⟩, ⟨146, true, (182091/1000000)⟩, ⟨157, true, (56413/500000)⟩, ⟨47, true, (49677/250000)⟩, ⟨346, true, (11087/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [21, 92, 84], ⟨24, true, (347611/1000000)⟩⟩, ⟨.polynomial 40, [15, 91, 11], ⟨35, true, (548201/1000000)⟩⟩, ⟨.polynomial 41, [8, 92, 49], ⟨45, true, (228151/500000)⟩⟩, ⟨.polynomial 43, [93, 41, 11], ⟨56, true, (5941/15625)⟩⟩, ⟨.polynomial 96, [94, 67, 5], ⟨78, false, (278467/500000)⟩⟩, ⟨.polynomial 96, [95, 42, 6], ⟨58, true, (699283/1000000)⟩⟩, ⟨.polynomial 46, [44, 26, 73], ⟨69, true, (390727/1000000)⟩⟩, ⟨.polynomial 47, [94, 69, 9], ⟨69, false, (585931/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, false, (585931/1000000)⟩, ⟨69, true, (390727/1000000)⟩, ⟨58, true, (699283/1000000)⟩, ⟨78, false, (278467/500000)⟩, ⟨56, true, (5941/15625)⟩, ⟨45, true, (228151/500000)⟩, ⟨35, true, (548201/1000000)⟩, ⟨24, true, (347611/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 90, [92, 20, 12], ⟨124, true, (532577/1000000)⟩⟩, ⟨.polynomial 49, [93, 18, 51], ⟨247, true, (202687/500000)⟩⟩, ⟨.polynomial 106, [22, 21, 78], ⟨128, true, (601/1250)⟩⟩, ⟨.polynomial 50, [20, 22, 47], ⟨278, true, (207143/500000)⟩⟩, ⟨.polynomial 51, [21, 91, 79], ⟨269, true, (180369/500000)⟩⟩, ⟨.polynomial 103, [24, 71, 15], ⟨269, false, (548617/1000000)⟩⟩, ⟨.polynomial 97, [93, 72, 29], ⟨278, false, (77697/125000)⟩⟩, ⟨.polynomial 104, [22, 28, 19], ⟨134, true, (438833/1000000)⟩⟩]
def state51 : List Endpoint := [⟨134, true, (438833/1000000)⟩, ⟨278, false, (77697/125000)⟩, ⟨269, false, (548617/1000000)⟩, ⟨269, true, (180369/500000)⟩, ⟨278, true, (207143/500000)⟩, ⟨128, true, (601/1250)⟩, ⟨247, true, (202687/500000)⟩, ⟨124, true, (532577/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 107, [26, 32, 21], ⟨135, true, (95689/200000)⟩⟩, ⟨.polynomial 91, [64, 89, 22], ⟨145, true, (18521/50000)⟩⟩, ⟨.polynomial 53, [23, 19, 21], ⟨158, true, (123843/250000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (31479/50000)⟩⟩, ⟨.polynomial 56, [4], ⟨145, false, (561167/1000000)⟩⟩, ⟨.polynomial 108, [4], ⟨345, false, (104311/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [88, 106, 114, 43, 61, 39, 94], ⟨167, true, (22111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 33, 113, 37, 114, 101, 97], ⟨478, true, (130111/1000000)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (130111/1000000)⟩, ⟨167, true, (22111/200000)⟩, ⟨345, false, (104311/200000)⟩, ⟨145, false, (561167/1000000)⟩, ⟨134, false, (31479/50000)⟩, ⟨158, true, (123843/250000)⟩, ⟨145, true, (18521/50000)⟩, ⟨135, true, (95689/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [69, 32, 62, 114, 112, 94, 50], ⟨179, true, (5257/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [17, 92, 45, 63, 22, 71, 98], ⟨457, true, (83751/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [21, 62, 113, 64, 23, 0, 100], ⟨456, true, (22087/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [22, 63, 114, 65, 21, 28], ⟨568, true, (34997/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [90, 30, 21, 115, 91, 82], ⟨56, false, (28723/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 31, 22, 116, 123, 114, 61], ⟨236, true, (15883/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [92, 45, 50, 67, 124, 115, 62], ⟨237, true, (29011/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [86, 73, 40, 115, 116, 109, 60], ⟨368, true, (26049/200000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (26049/200000)⟩, ⟨237, true, (29011/125000)⟩, ⟨236, true, (15883/125000)⟩, ⟨56, false, (28723/50000)⟩, ⟨568, true, (34997/200000)⟩, ⟨456, true, (22087/125000)⟩, ⟨457, true, (83751/500000)⟩, ⟨179, true, (5257/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨368, true, (26049/200000)⟩, ⟨237, true, (29011/125000)⟩, ⟨236, true, (15883/125000)⟩, ⟨56, false, (28723/50000)⟩, ⟨568, true, (34997/200000)⟩, ⟨456, true, (22087/125000)⟩, ⟨457, true, (83751/500000)⟩, ⟨179, true, (5257/40000)⟩, ⟨478, true, (130111/1000000)⟩, ⟨167, true, (22111/200000)⟩, ⟨345, false, (104311/200000)⟩, ⟨145, false, (561167/1000000)⟩, ⟨134, false, (31479/50000)⟩, ⟨158, true, (123843/250000)⟩, ⟨134, true, (438833/1000000)⟩, ⟨278, false, (77697/125000)⟩, ⟨269, false, (548617/1000000)⟩, ⟨269, true, (180369/500000)⟩, ⟨278, true, (207143/500000)⟩, ⟨128, true, (601/1250)⟩, ⟨247, true, (202687/500000)⟩, ⟨124, true, (532577/1000000)⟩, ⟨69, false, (585931/1000000)⟩, ⟨58, true, (699283/1000000)⟩, ⟨56, true, (5941/15625)⟩, ⟨35, true, (548201/1000000)⟩, ⟨24, true, (347611/1000000)⟩, ⟨469, true, (218607/1000000)⟩, ⟨578, true, (226561/1000000)⟩, ⟨689, true, (49391/250000)⟩, ⟨178, true, (31197/200000)⟩, ⟨146, true, (182091/1000000)⟩, ⟨157, true, (56413/500000)⟩, ⟨47, true, (49677/250000)⟩, ⟨346, true, (11087/100000)⟩, ⟨267, true, (87369/500000)⟩, ⟨268, true, (65157/500000)⟩, ⟨126, true, (128743/500000)⟩, ⟨136, true, (9117/62500)⟩, ⟨789, true, (161919/1000000)⟩, ⟨137, true, (38147/200000)⟩, ⟨148, true, (6153/31250)⟩, ⟨79, true, (61843/500000)⟩, ⟨489, true, (21761/200000)⟩, ⟨248, true, (113263/1000000)⟩, ⟨15, true, (12307/100000)⟩, ⟨18, true, (200393/500000)⟩, ⟨25, true, (93011/250000)⟩, ⟨678, true, (54617/500000)⟩, ⟨467, true, (34409/250000)⟩, ⟨59, true, (10811/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 44, 45, 47, 48, 51, 52, 54, 55, 56, 65, 67, 68, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [51, 49, 35, 80, 76, 69, 65], ⟨569, true, (135881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [57, 28, 18, 81, 57], ⟨469, false, (422757/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [57, 66, 38, 39, 22, 70, 10], ⟨467, true, (69573/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [19, 66, 78, 38, 82, 30], ⟨479, true, (77351/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [19, 52, 40, 39, 83, 0, 47], ⟨469, true, (221267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [59, 34, 22, 41, 93, 51, 89], ⟨16, true, (8787/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [60, 45, 81, 24, 94, 52, 90], ⟨17, true, (125657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 39, 75, 13, 33, 54, 95], ⟨27, true, (38087/200000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (38087/200000)⟩, ⟨17, true, (125657/1000000)⟩, ⟨16, true, (8787/40000)⟩, ⟨469, true, (221267/1000000)⟩, ⟨479, true, (77351/500000)⟩, ⟨467, true, (69573/500000)⟩, ⟨469, false, (422757/1000000)⟩, ⟨569, true, (135881/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 40, 76, 14, 95, 32, 2], ⟨67, true, (178411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 41, 77, 15, 95, 32, 55], ⟨78, true, (385003/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 42, 78, 16, 20, 22], ⟨347, false, (485097/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [64, 18, 7, 79, 78, 75, 40], ⟨678, true, (55173/500000)⟩⟩, ⟨.polynomial 58, [4, 97, 89], ⟨25, true, (75287/200000)⟩⟩, ⟨.polynomial 109, [46, 98, 19], ⟨45, true, (45921/100000)⟩⟩, ⟨.polynomial 59, [47, 56, 10], ⟨49, true, (59637/125000)⟩⟩, ⟨.polynomial 60, [100, 5, 43], ⟨58, true, (176141/250000)⟩⟩]
def state55 : List Endpoint := [⟨58, true, (176141/250000)⟩, ⟨49, true, (59637/125000)⟩, ⟨45, true, (45921/100000)⟩, ⟨25, true, (75287/200000)⟩, ⟨678, true, (55173/500000)⟩, ⟨347, false, (485097/1000000)⟩, ⟨78, true, (385003/1000000)⟩, ⟨67, true, (178411/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 60, [75, 101, 6], ⟨578, false, (99623/250000)⟩⟩, ⟨.polynomial 61, [11, 100, 81], ⟨18, true, (16227/40000)⟩⟩, ⟨.polynomial 62, [9, 60, 81], ⟨69, true, (395097/1000000)⟩⟩, ⟨.polynomial 92, [20, 94, 90], ⟨239, true, (52261/125000)⟩⟩, ⟨.polynomial 63, [100, 55, 17], ⟨247, true, (101721/250000)⟩⟩, ⟨.polynomial 65, [99, 57, 25], ⟨258, true, (398299/1000000)⟩⟩, ⟨.polynomial 66, [56, 95, 19], ⟨347, true, (42877/125000)⟩⟩, ⟨.polynomial 67, [57, 95, 18], ⟨349, true, (425137/1000000)⟩⟩]
def state56 : List Endpoint := [⟨349, true, (425137/1000000)⟩, ⟨347, true, (42877/125000)⟩, ⟨258, true, (398299/1000000)⟩, ⟨247, true, (101721/250000)⟩, ⟨239, true, (52261/125000)⟩, ⟨69, true, (395097/1000000)⟩, ⟨18, true, (16227/40000)⟩, ⟨578, false, (99623/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 93, [62, 24, 88], ⟨138, true, (369117/1000000)⟩⟩, ⟨.polynomial 68, [65, 96, 32], ⟨139, true, (10379/25000)⟩⟩, ⟨.polynomial 69, [99, 26, 14], ⟨378, true, (333591/1000000)⟩⟩, ⟨.polynomial 70, [27, 99, 56], ⟨389, true, (420809/1000000)⟩⟩, ⟨.polynomial 98, [34, 96, 60], ⟨145, true, (23333/62500)⟩⟩, ⟨.polynomial 1, [97, 25, 36], ⟨149, true, (379127/1000000)⟩⟩, ⟨.polynomial 72, [39, 37, 93], ⟨169, true, (16749/50000)⟩⟩, ⟨.polynomial 73, [61, 38, 70], ⟨189, true, (449329/1000000)⟩⟩]
def state57 : List Endpoint := [⟨189, true, (449329/1000000)⟩, ⟨169, true, (16749/50000)⟩, ⟨149, true, (379127/1000000)⟩, ⟨145, true, (23333/62500)⟩, ⟨389, true, (420809/1000000)⟩, ⟨378, true, (333591/1000000)⟩, ⟨139, true, (10379/25000)⟩, ⟨138, true, (369117/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 3, [18, 14, 118, 77, 91], ⟨14, true, (125857/500000)⟩⟩, ⟨.polynomial 4, [17, 117, 83, 15, 91], ⟨15, true, (62397/500000)⟩⟩, ⟨.polynomial 74, [115, 113, 14, 78, 88], ⟨234, true, (127663/1000000)⟩⟩, ⟨.polynomial 105, [0, 76, 56, 109, 47], ⟨248, true, (29649/250000)⟩⟩, ⟨.polynomial 75, [0, 105, 115, 106, 93], ⟨489, true, (109523/1000000)⟩⟩, ⟨.polynomial 10, [21, 106, 87, 107, 97], ⟨589, true, (54767/500000)⟩⟩, ⟨.polynomial 76, [125, 55, 19, 118, 36], ⟨26, true, (2598/15625)⟩⟩, ⟨.polynomial 99, [124, 78, 29, 104, 22], ⟨79, true, (3191/25000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (3191/25000)⟩, ⟨26, true, (2598/15625)⟩, ⟨589, true, (54767/500000)⟩, ⟨489, true, (109523/1000000)⟩, ⟨248, true, (29649/250000)⟩, ⟨234, true, (127663/1000000)⟩, ⟨15, true, (62397/500000)⟩, ⟨14, true, (125857/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨79, true, (3191/25000)⟩, ⟨26, true, (2598/15625)⟩, ⟨589, true, (54767/500000)⟩, ⟨489, true, (109523/1000000)⟩, ⟨248, true, (29649/250000)⟩, ⟨15, true, (62397/500000)⟩, ⟨14, true, (125857/500000)⟩, ⟨189, true, (449329/1000000)⟩, ⟨169, true, (16749/50000)⟩, ⟨149, true, (379127/1000000)⟩, ⟨145, true, (23333/62500)⟩, ⟨389, true, (420809/1000000)⟩, ⟨378, true, (333591/1000000)⟩, ⟨139, true, (10379/25000)⟩, ⟨138, true, (369117/1000000)⟩, ⟨349, true, (425137/1000000)⟩, ⟨347, true, (42877/125000)⟩, ⟨258, true, (398299/1000000)⟩, ⟨247, true, (101721/250000)⟩, ⟨239, true, (52261/125000)⟩, ⟨18, true, (16227/40000)⟩, ⟨58, true, (176141/250000)⟩, ⟨49, true, (59637/125000)⟩, ⟨25, true, (75287/200000)⟩, ⟨678, true, (55173/500000)⟩, ⟨347, false, (485097/1000000)⟩, ⟨78, true, (385003/1000000)⟩, ⟨67, true, (178411/1000000)⟩, ⟨27, true, (38087/200000)⟩, ⟨17, true, (125657/1000000)⟩, ⟨16, true, (8787/40000)⟩, ⟨469, true, (221267/1000000)⟩, ⟨467, true, (69573/500000)⟩, ⟨569, true, (135881/1000000)⟩, ⟨368, true, (26049/200000)⟩, ⟨237, true, (29011/125000)⟩, ⟨236, true, (15883/125000)⟩, ⟨56, false, (28723/50000)⟩, ⟨456, true, (22087/125000)⟩, ⟨457, true, (83751/500000)⟩, ⟨478, true, (130111/1000000)⟩, ⟨145, false, (561167/1000000)⟩, ⟨134, false, (31479/50000)⟩, ⟨158, true, (123843/250000)⟩, ⟨134, true, (438833/1000000)⟩, ⟨278, false, (77697/125000)⟩, ⟨269, false, (548617/1000000)⟩, ⟨269, true, (180369/500000)⟩, ⟨128, true, (601/1250)⟩, ⟨124, true, (532577/1000000)⟩, ⟨69, false, (585931/1000000)⟩, ⟨35, true, (548201/1000000)⟩, ⟨24, true, (347611/1000000)⟩, ⟨578, true, (226561/1000000)⟩, ⟨689, true, (49391/250000)⟩, ⟨146, true, (182091/1000000)⟩, ⟨268, true, (65157/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 45, 46, 48, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 65, 66, 68, 69, 71, 76, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [92, 43, 20, 76, 65], ⟨148, true, (200727/1000000)⟩⟩, ⟨.polynomial 17, [91, 3, 89, 73, 59], ⟨59, true, (54151/500000)⟩⟩, ⟨.polynomial 80, [87, 71, 83, 33, 48], ⟨479, true, (155153/1000000)⟩⟩, ⟨.polynomial 82, [52, 94, 77, 26, 21, 8, 69], ⟨127, true, (49027/250000)⟩⟩, ⟨.polynomial 20, [48, 95, 78, 55, 20, 9, 70], ⟨137, true, (195073/1000000)⟩⟩, ⟨.polynomial 100, [29, 3, 59, 96, 74, 26, 42], ⟨789, true, (166849/1000000)⟩⟩, ⟨.polynomial 83, [93, 6, 17, 34, 25, 32, 66], ⟨37, true, (144309/500000)⟩⟩, ⟨.polynomial 85, [27, 54, 14, 8, 97, 63, 71], ⟨126, true, (66507/250000)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (66507/250000)⟩, ⟨37, true, (144309/500000)⟩, ⟨789, true, (166849/1000000)⟩, ⟨137, true, (195073/1000000)⟩, ⟨127, true, (49027/250000)⟩, ⟨479, true, (155153/1000000)⟩, ⟨59, true, (54151/500000)⟩, ⟨148, true, (200727/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 95, [7, 44, 22, 94, 88, 0, 50], ⟨268, true, (134333/1000000)⟩⟩, ⟨.polynomial 110, [17, 96, 87, 57, 22, 0, 69], ⟨136, true, (75093/500000)⟩⟩, ⟨.polynomial 111, [62, 89, 96, 3, 103, 45, 35], ⟨26, true, (41617/250000)⟩⟩, ⟨.polynomial 25, [28, 88, 13, 46, 93, 23, 71], ⟨357, true, (177451/1000000)⟩⟩, ⟨.polynomial 27, [35, 86, 95, 18, 103, 61, 53], ⟨27, true, (96181/500000)⟩⟩, ⟨.polynomial 30, [82, 62, 94, 68, 60, 87, 72], ⟨267, true, (89201/500000)⟩⟩, ⟨.polynomial 101, [83, 24, 85, 69, 47, 88, 73], ⟨567, true, (114681/1000000)⟩⟩, ⟨.polynomial 86, [102, 46, 26, 101, 34, 88, 75], ⟨346, true, (14061/125000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (14061/125000)⟩, ⟨567, true, (114681/1000000)⟩, ⟨267, true, (89201/500000)⟩, ⟨27, true, (96181/500000)⟩, ⟨357, true, (177451/1000000)⟩, ⟨26, true, (41617/250000)⟩, ⟨136, true, (75093/500000)⟩, ⟨268, true, (134333/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 31, [36, 13, 104, 90, 106, 56, 74], ⟨47, true, (40459/200000)⟩⟩, ⟨.polynomial 87, [37, 88, 24, 108, 107, 70, 81], ⟨157, true, (57379/500000)⟩⟩, ⟨.polynomial 88, [110, 26, 21, 48, 40, 88, 82], ⟨146, true, (1847/10000)⟩⟩, ⟨.polynomial 32, [95, 48, 40, 93, 111, 1, 85], ⟨178, true, (158301/1000000)⟩⟩, ⟨.polynomial 89, [29, 54, 33, 93, 35, 90, 62], ⟨689, true, (101279/500000)⟩⟩, ⟨.polynomial 36, [112, 0, 47, 54, 42, 90, 71], ⟨578, true, (14579/62500)⟩⟩, ⟨.polynomial 102, [108, 16, 69, 62, 107, 46, 67], ⟨469, true, (111839/500000)⟩⟩, ⟨.polynomial 38, [12, 116, 109], ⟨24, true, (88117/250000)⟩⟩]
def state61 : List Endpoint := [⟨24, true, (88117/250000)⟩, ⟨469, true, (111839/500000)⟩, ⟨578, true, (14579/62500)⟩, ⟨689, true, (101279/500000)⟩, ⟨178, true, (158301/1000000)⟩, ⟨146, true, (1847/10000)⟩, ⟨157, true, (57379/500000)⟩, ⟨47, true, (40459/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨24, true, (88117/250000)⟩, ⟨469, true, (111839/500000)⟩, ⟨578, true, (14579/62500)⟩, ⟨689, true, (101279/500000)⟩, ⟨178, true, (158301/1000000)⟩, ⟨146, true, (1847/10000)⟩, ⟨157, true, (57379/500000)⟩, ⟨47, true, (40459/200000)⟩, ⟨346, true, (14061/125000)⟩, ⟨567, true, (114681/1000000)⟩, ⟨267, true, (89201/500000)⟩, ⟨27, true, (96181/500000)⟩, ⟨357, true, (177451/1000000)⟩, ⟨26, true, (41617/250000)⟩, ⟨136, true, (75093/500000)⟩, ⟨268, true, (134333/1000000)⟩, ⟨126, true, (66507/250000)⟩, ⟨37, true, (144309/500000)⟩, ⟨789, true, (166849/1000000)⟩, ⟨137, true, (195073/1000000)⟩, ⟨127, true, (49027/250000)⟩, ⟨59, true, (54151/500000)⟩, ⟨148, true, (200727/1000000)⟩, ⟨79, true, (3191/25000)⟩, ⟨489, true, (109523/1000000)⟩, ⟨248, true, (29649/250000)⟩, ⟨169, true, (16749/50000)⟩, ⟨378, true, (333591/1000000)⟩, ⟨239, true, (52261/125000)⟩, ⟨18, true, (16227/40000)⟩, ⟨678, true, (55173/500000)⟩, ⟨78, true, (385003/1000000)⟩, ⟨67, true, (178411/1000000)⟩, ⟨17, true, (125657/1000000)⟩, ⟨467, true, (69573/500000)⟩, ⟨56, false, (28723/50000)⟩, ⟨456, true, (22087/125000)⟩, ⟨457, true, (83751/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 32, 36, 43, 44, 48, 50, 51, 53, 56, 61, 62, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 39, [11, 71, 64], ⟨25, true, (189181/500000)⟩⟩, ⟨.polynomial 40, [18, 72, 13], ⟨35, true, (559069/1000000)⟩⟩, ⟨.polynomial 41, [9, 73, 39], ⟨45, true, (462797/1000000)⟩⟩, ⟨.polynomial 43, [74, 35, 12], ⟨56, true, (96523/250000)⟩⟩, ⟨.polynomial 96, [75, 50, 6], ⟨78, false, (550231/1000000)⟩⟩, ⟨.polynomial 96, [76, 36, 7], ⟨58, true, (711267/1000000)⟩⟩, ⟨.polynomial 46, [38, 29, 56], ⟨69, true, (399051/1000000)⟩⟩, ⟨.polynomial 47, [76, 52, 10], ⟨69, false, (580937/1000000)⟩⟩]
def state62 : List Endpoint := [⟨69, false, (580937/1000000)⟩, ⟨69, true, (399051/1000000)⟩, ⟨58, true, (711267/1000000)⟩, ⟨78, false, (550231/1000000)⟩, ⟨56, true, (96523/250000)⟩, ⟨45, true, (462797/1000000)⟩, ⟨35, true, (559069/1000000)⟩, ⟨25, true, (189181/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 90, [75, 24, 13], ⟨124, true, (33983/62500)⟩⟩, ⟨.polynomial 49, [76, 19, 43], ⟨247, true, (102637/250000)⟩⟩, ⟨.polynomial 106, [26, 25, 61], ⟨128, true, (493361/1000000)⟩⟩, ⟨.polynomial 50, [21, 26, 41], ⟨278, true, (423081/1000000)⟩⟩, ⟨.polynomial 51, [22, 74, 62], ⟨269, true, (182201/500000)⟩⟩, ⟨.polynomial 103, [28, 54, 16], ⟨269, false, (134901/250000)⟩⟩, ⟨.polynomial 97, [76, 55, 32], ⟨278, false, (308323/500000)⟩⟩, ⟨.polynomial 104, [23, 29, 20], ⟨134, true, (223687/500000)⟩⟩]
def state63 : List Endpoint := [⟨134, true, (223687/500000)⟩, ⟨278, false, (308323/500000)⟩, ⟨269, false, (134901/250000)⟩, ⟨269, true, (182201/500000)⟩, ⟨278, true, (423081/1000000)⟩, ⟨128, true, (493361/1000000)⟩, ⟨247, true, (102637/250000)⟩, ⟨124, true, (33983/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 107, [28, 35, 22], ⟨135, true, (243641/500000)⟩⟩, ⟨.polynomial 91, [54, 72, 23], ⟨145, true, (18763/50000)⟩⟩, ⟨.polynomial 53, [24, 20, 22], ⟨158, true, (506323/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (31237/50000)⟩⟩, ⟨.polynomial 56, [4], ⟨145, false, (276313/500000)⟩⟩, ⟨.polynomial 108, [4], ⟨345, false, (256359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [71, 89, 95, 35, 55, 42, 77], ⟨167, true, (55649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 35, 94, 40, 95, 84, 80], ⟨478, true, (4083/31250)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (4083/31250)⟩, ⟨167, true, (55649/500000)⟩, ⟨345, false, (256359/500000)⟩, ⟨145, false, (276313/500000)⟩, ⟨134, false, (31237/50000)⟩, ⟨158, true, (506323/1000000)⟩, ⟨145, true, (18763/50000)⟩, ⟨135, true, (243641/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [59, 33, 56, 95, 94, 77, 50], ⟨179, true, (66087/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [17, 75, 48, 57, 22, 61, 81], ⟨457, true, (42647/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [21, 56, 95, 58, 23, 0, 83], ⟨456, true, (90137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [22, 57, 96, 59, 21, 29], ⟨568, true, (182067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [73, 31, 21, 97, 74, 49], ⟨56, false, (113889/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 32, 22, 98, 104, 97, 57], ⟨236, true, (127493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [75, 48, 53, 61, 105, 98, 58], ⟨237, true, (58949/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [69, 65, 41, 98, 99, 92, 58], ⟨368, true, (130479/1000000)⟩⟩]
def state65 : List Endpoint := [⟨368, true, (130479/1000000)⟩, ⟨237, true, (58949/250000)⟩, ⟨236, true, (127493/1000000)⟩, ⟨56, false, (113889/200000)⟩, ⟨568, true, (182067/1000000)⟩, ⟨456, true, (90137/500000)⟩, ⟨457, true, (42647/250000)⟩, ⟨179, true, (66087/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [70, 66, 42, 99, 95, 88, 84], ⟨569, true, (4261/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [76, 34, 20, 100, 76], ⟨469, false, (419093/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [76, 85, 49, 50, 24, 89, 10], ⟨467, true, (70137/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [21, 85, 97, 45, 101, 36], ⟨479, true, (1977/12500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [21, 66, 51, 46, 102, 0, 60], ⟨469, true, (224707/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [78, 40, 24, 52, 111, 66, 107], ⟨16, true, (111497/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [79, 56, 100, 26, 112, 67, 108], ⟨17, true, (3943/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 45, 94, 13, 39, 38, 113], ⟨27, true, (194903/1000000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (194903/1000000)⟩, ⟨17, true, (3943/31250)⟩, ⟨16, true, (111497/500000)⟩, ⟨469, true, (224707/1000000)⟩, ⟨479, true, (1977/12500)⟩, ⟨467, true, (70137/500000)⟩, ⟨469, false, (419093/1000000)⟩, ⟨569, true, (4261/31250)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 46, 95, 14, 113, 36, 2], ⟨67, true, (182451/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 47, 96, 15, 113, 35, 70], ⟨78, true, (390847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 48, 97, 16, 20, 22], ⟨347, false, (95231/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [83, 18, 7, 98, 97, 94, 46], ⟨678, true, (55587/500000)⟩⟩, ⟨.polynomial 58, [4, 115, 108], ⟨25, true, (380903/1000000)⟩⟩, ⟨.polynomial 59, [52, 68, 9], ⟨49, true, (97619/200000)⟩⟩, ⟨.polynomial 60, [117, 4, 48], ⟨58, true, (717111/1000000)⟩⟩, ⟨.polynomial 60, [93, 118, 5], ⟨578, false, (49081/125000)⟩⟩]
def state67 : List Endpoint := [⟨578, false, (49081/125000)⟩, ⟨58, true, (717111/1000000)⟩, ⟨49, true, (97619/200000)⟩, ⟨25, true, (380903/1000000)⟩, ⟨678, true, (55587/500000)⟩, ⟨347, false, (95231/200000)⟩, ⟨78, true, (390847/1000000)⟩, ⟨67, true, (182451/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨578, false, (49081/125000)⟩, ⟨58, true, (717111/1000000)⟩, ⟨49, true, (97619/200000)⟩, ⟨25, true, (380903/1000000)⟩, ⟨678, true, (55587/500000)⟩, ⟨347, false, (95231/200000)⟩, ⟨78, true, (390847/1000000)⟩, ⟨67, true, (182451/1000000)⟩, ⟨27, true, (194903/1000000)⟩, ⟨17, true, (3943/31250)⟩, ⟨16, true, (111497/500000)⟩, ⟨469, true, (224707/1000000)⟩, ⟨479, true, (1977/12500)⟩, ⟨467, true, (70137/500000)⟩, ⟨469, false, (419093/1000000)⟩, ⟨569, true, (4261/31250)⟩, ⟨368, true, (130479/1000000)⟩, ⟨237, true, (58949/250000)⟩, ⟨236, true, (127493/1000000)⟩, ⟨56, false, (113889/200000)⟩, ⟨568, true, (182067/1000000)⟩, ⟨456, true, (90137/500000)⟩, ⟨457, true, (42647/250000)⟩, ⟨179, true, (66087/500000)⟩, ⟨478, true, (4083/31250)⟩, ⟨167, true, (55649/500000)⟩, ⟨145, false, (276313/500000)⟩, ⟨134, false, (31237/50000)⟩, ⟨158, true, (506323/1000000)⟩, ⟨134, true, (223687/500000)⟩, ⟨278, false, (308323/500000)⟩, ⟨269, false, (134901/250000)⟩, ⟨269, true, (182201/500000)⟩, ⟨128, true, (493361/1000000)⟩, ⟨124, true, (33983/62500)⟩, ⟨69, false, (580937/1000000)⟩, ⟨35, true, (559069/1000000)⟩, ⟨24, true, (88117/250000)⟩, ⟨578, true, (14579/62500)⟩, ⟨689, true, (101279/500000)⟩, ⟨178, true, (158301/1000000)⟩, ⟨146, true, (1847/10000)⟩, ⟨157, true, (57379/500000)⟩, ⟨346, true, (14061/125000)⟩, ⟨267, true, (89201/500000)⟩, ⟨136, true, (75093/500000)⟩, ⟨268, true, (134333/1000000)⟩, ⟨789, true, (166849/1000000)⟩, ⟨137, true, (195073/1000000)⟩, ⟨59, true, (54151/500000)⟩, ⟨148, true, (200727/1000000)⟩, ⟨79, true, (3191/25000)⟩, ⟨248, true, (29649/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 37, 39, 40, 46, 48, 50, 51, 52, 53, 54, 56, 58, 62, 63, 66, 67, 69, 70, 71, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 61, [10, 84, 66], ⟨18, true, (204497/500000)⟩⟩, ⟨.polynomial 62, [8, 52, 66], ⟨69, true, (403091/1000000)⟩⟩, ⟨.polynomial 0, [86, 0, 41], ⟨89, true, (698649/1000000)⟩⟩, ⟨.polynomial 92, [20, 80, 76], ⟨239, true, (105449/250000)⟩⟩, ⟨.polynomial 63, [86, 48, 17], ⟨247, true, (102919/250000)⟩⟩, ⟨.polynomial 65, [85, 51, 25], ⟨258, true, (2047/5000)⟩⟩, ⟨.polynomial 66, [49, 81, 19], ⟨347, true, (172881/500000)⟩⟩, ⟨.polynomial 67, [50, 81, 18], ⟨349, true, (86039/200000)⟩⟩]
def state68 : List Endpoint := [⟨349, true, (86039/200000)⟩, ⟨347, true, (172881/500000)⟩, ⟨258, true, (2047/5000)⟩, ⟨247, true, (102919/250000)⟩, ⟨239, true, (105449/250000)⟩, ⟨89, true, (698649/1000000)⟩, ⟨69, true, (403091/1000000)⟩, ⟨18, true, (204497/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 93, [53, 24, 74], ⟨138, true, (74733/200000)⟩⟩, ⟨.polynomial 68, [57, 82, 32], ⟨139, true, (420247/1000000)⟩⟩, ⟨.polynomial 69, [85, 26, 14], ⟨378, true, (334653/1000000)⟩⟩, ⟨.polynomial 70, [27, 85, 50], ⟨389, true, (426037/1000000)⟩⟩, ⟨.polynomial 98, [34, 82, 54], ⟨145, true, (189173/500000)⟩⟩, ⟨.polynomial 1, [83, 25, 36], ⟨149, true, (191667/500000)⟩⟩, ⟨.polynomial 72, [39, 37, 79], ⟨169, true, (42059/125000)⟩⟩, ⟨.polynomial 73, [55, 38, 62], ⟨189, true, (114331/250000)⟩⟩]
def state69 : List Endpoint := [⟨189, true, (114331/250000)⟩, ⟨169, true, (42059/125000)⟩, ⟨149, true, (191667/500000)⟩, ⟨145, true, (189173/500000)⟩, ⟨389, true, (426037/1000000)⟩, ⟨378, true, (334653/1000000)⟩, ⟨139, true, (420247/1000000)⟩, ⟨138, true, (74733/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 112, [103, 101, 18, 15, 76], ⟨14, true, (3217/12500)⟩⟩, ⟨.polynomial 4, [18, 102, 66, 16, 77], ⟨15, true, (1013/8000)⟩⟩, ⟨.polynomial 74, [101, 99, 14, 70, 74], ⟨234, true, (32677/250000)⟩⟩, ⟨.polynomial 105, [0, 69, 53, 95, 46], ⟨248, true, (15367/125000)⟩⟩, ⟨.polynomial 75, [0, 91, 101, 92, 79], ⟨489, true, (27527/250000)⟩⟩, ⟨.polynomial 10, [22, 92, 70, 93, 83], ⟨589, true, (111251/1000000)⟩⟩, ⟨.polynomial 76, [110, 54, 20, 104, 36], ⟨26, true, (21289/125000)⟩⟩, ⟨.polynomial 99, [109, 70, 29, 90, 23], ⟨79, true, (33023/250000)⟩⟩]
def state70 : List Endpoint := [⟨79, true, (33023/250000)⟩, ⟨26, true, (21289/125000)⟩, ⟨589, true, (111251/1000000)⟩, ⟨489, true, (27527/250000)⟩, ⟨248, true, (15367/125000)⟩, ⟨234, true, (32677/250000)⟩, ⟨15, true, (1013/8000)⟩, ⟨14, true, (3217/12500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [111, 52, 23, 96, 85], ⟨148, true, (40913/200000)⟩⟩, ⟨.polynomial 17, [110, 3, 22, 93, 79], ⟨59, true, (2729/25000)⟩⟩, ⟨.polynomial 80, [107, 91, 103, 37, 57], ⟨479, true, (158337/1000000)⟩⟩, ⟨.polynomial 82, [61, 113, 97, 30, 22, 9, 89], ⟨127, true, (50043/250000)⟩⟩, ⟨.polynomial 20, [57, 114, 98, 64, 21, 10, 90], ⟨137, true, (199103/1000000)⟩⟩, ⟨.polynomial 100, [33, 3, 68, 115, 94, 30, 48], ⟨789, true, (171509/1000000)⟩⟩, ⟨.polynomial 83, [113, 6, 18, 38, 26, 36, 86], ⟨37, true, (296839/1000000)⟩⟩, ⟨.polynomial 85, [30, 63, 15, 8, 116, 77, 91], ⟨126, true, (54631/200000)⟩⟩]
def state71 : List Endpoint := [⟨126, true, (54631/200000)⟩, ⟨37, true, (296839/1000000)⟩, ⟨789, true, (171509/1000000)⟩, ⟨137, true, (199103/1000000)⟩, ⟨127, true, (50043/250000)⟩, ⟨479, true, (158337/1000000)⟩, ⟨59, true, (2729/25000)⟩, ⟨148, true, (40913/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 95, [7, 50, 23, 114, 108, 0, 59], ⟨268, true, (138033/1000000)⟩⟩, ⟨.polynomial 110, [18, 116, 107, 66, 23, 0, 89], ⟨136, true, (15423/100000)⟩⟩, ⟨.polynomial 111, [71, 109, 116, 3, 122, 51, 39], ⟨26, true, (172873/1000000)⟩⟩, ⟨.polynomial 25, [29, 108, 13, 52, 113, 24, 91], ⟨357, true, (44973/250000)⟩⟩, ⟨.polynomial 27, [39, 106, 115, 19, 122, 70, 62], ⟨27, true, (99457/500000)⟩⟩, ⟨.polynomial 30, [102, 71, 114, 78, 69, 107, 92], ⟨267, true, (45323/250000)⟩⟩, ⟨.polynomial 101, [103, 25, 105, 79, 53, 108, 93], ⟨567, true, (4641/40000)⟩⟩, ⟨.polynomial 86, [122, 50, 27, 121, 35, 108, 95], ⟨346, true, (113801/1000000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (113801/1000000)⟩, ⟨567, true, (4641/40000)⟩, ⟨267, true, (45323/250000)⟩, ⟨27, true, (99457/500000)⟩, ⟨357, true, (44973/250000)⟩, ⟨26, true, (172873/1000000)⟩, ⟨136, true, (15423/100000)⟩, ⟨268, true, (138033/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨346, true, (113801/1000000)⟩, ⟨567, true, (4641/40000)⟩, ⟨267, true, (45323/250000)⟩, ⟨27, true, (99457/500000)⟩, ⟨357, true, (44973/250000)⟩, ⟨26, true, (172873/1000000)⟩, ⟨136, true, (15423/100000)⟩, ⟨268, true, (138033/1000000)⟩, ⟨126, true, (54631/200000)⟩, ⟨37, true, (296839/1000000)⟩, ⟨789, true, (171509/1000000)⟩, ⟨137, true, (199103/1000000)⟩, ⟨127, true, (50043/250000)⟩, ⟨479, true, (158337/1000000)⟩, ⟨59, true, (2729/25000)⟩, ⟨148, true, (40913/200000)⟩, ⟨79, true, (33023/250000)⟩, ⟨489, true, (27527/250000)⟩, ⟨248, true, (15367/125000)⟩, ⟨189, true, (114331/250000)⟩, ⟨169, true, (42059/125000)⟩, ⟨149, true, (191667/500000)⟩, ⟨378, true, (334653/1000000)⟩, ⟨139, true, (420247/1000000)⟩, ⟨349, true, (86039/200000)⟩, ⟨239, true, (105449/250000)⟩, ⟨89, true, (698649/1000000)⟩, ⟨18, true, (204497/500000)⟩, ⟨58, true, (717111/1000000)⟩, ⟨49, true, (97619/200000)⟩, ⟨678, true, (55587/500000)⟩, ⟨78, true, (390847/1000000)⟩, ⟨67, true, (182451/1000000)⟩, ⟨17, true, (3943/31250)⟩, ⟨16, true, (111497/500000)⟩, ⟨467, true, (70137/500000)⟩, ⟨569, true, (4261/31250)⟩, ⟨368, true, (130479/1000000)⟩, ⟨56, false, (113889/200000)⟩, ⟨456, true, (90137/500000)⟩, ⟨457, true, (42647/250000)⟩, ⟨478, true, (4083/31250)⟩, ⟨134, false, (31237/50000)⟩, ⟨278, false, (308323/500000)⟩, ⟨269, true, (182201/500000)⟩, ⟨69, false, (580937/1000000)⟩, ⟨578, true, (14579/62500)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 24, 25, 26, 29, 30, 32, 36, 37, 39, 41, 42, 44, 46, 47, 49, 50, 53, 55, 56, 59, 61, 62, 64, 67, 70, 72, 75, 78, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 31, [27, 13, 26, 63, 78, 41, 48], ⟨47, true, (205629/1000000)⟩⟩, ⟨.polynomial 87, [28, 61, 20, 80, 79, 47, 54], ⟨157, true, (11667/100000)⟩⟩, ⟨.polynomial 88, [82, 22, 19, 36, 31, 61, 55], ⟨146, true, (37381/200000)⟩⟩, ⟨.polynomial 32, [68, 36, 31, 66, 83, 1, 58], ⟨178, true, (32167/200000)⟩⟩, ⟨.polynomial 89, [25, 41, 27, 66, 28, 63, 46], ⟨689, true, (103329/500000)⟩⟩, ⟨.polynomial 36, [84, 0, 36, 41, 33, 63, 50], ⟨578, true, (119809/500000)⟩⟩, ⟨.polynomial 102, [81, 16, 50, 47, 80, 36, 49], ⟨469, true, (57049/250000)⟩⟩, ⟨.polynomial 38, [12, 88, 82], ⟨24, true, (358873/1000000)⟩⟩]
def state73 : List Endpoint := [⟨24, true, (358873/1000000)⟩, ⟨469, true, (57049/250000)⟩, ⟨578, true, (119809/500000)⟩, ⟨689, true, (103329/500000)⟩, ⟨178, true, (32167/200000)⟩, ⟨146, true, (37381/200000)⟩, ⟨157, true, (11667/100000)⟩, ⟨47, true, (205629/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 39, [11, 87, 80], ⟨25, true, (192457/500000)⟩⟩, ⟨.polynomial 40, [18, 88, 13], ⟨35, true, (569731/1000000)⟩⟩, ⟨.polynomial 41, [9, 89, 50], ⟨45, true, (469217/1000000)⟩⟩, ⟨.polynomial 43, [90, 43, 12], ⟨56, true, (97869/250000)⟩⟩, ⟨.polynomial 96, [91, 66, 6], ⟨78, false, (543877/1000000)⟩⟩, ⟨.polynomial 96, [92, 44, 7], ⟨58, true, (144693/200000)⟩⟩, ⟨.polynomial 46, [46, 30, 72], ⟨69, true, (407543/1000000)⟩⟩, ⟨.polynomial 47, [92, 68, 10], ⟨69, false, (576837/1000000)⟩⟩]
def state74 : List Endpoint := [⟨69, false, (576837/1000000)⟩, ⟨69, true, (407543/1000000)⟩, ⟨58, true, (144693/200000)⟩, ⟨78, false, (543877/1000000)⟩, ⟨56, true, (97869/250000)⟩, ⟨45, true, (469217/1000000)⟩, ⟨35, true, (569731/1000000)⟩, ⟨25, true, (192457/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 90, [91, 24, 13], ⟨124, true, (27653/50000)⟩⟩, ⟨.polynomial 49, [92, 19, 52], ⟨247, true, (207283/500000)⟩⟩, ⟨.polynomial 106, [26, 25, 77], ⟨128, true, (126047/250000)⟩⟩, ⟨.polynomial 50, [21, 26, 49], ⟨278, true, (430499/1000000)⟩⟩, ⟨.polynomial 51, [22, 90, 78], ⟨269, true, (91823/250000)⟩⟩, ⟨.polynomial 103, [28, 71, 16], ⟨269, false, (132951/250000)⟩⟩, ⟨.polynomial 97, [92, 72, 32], ⟨278, false, (305993/500000)⟩⟩, ⟨.polynomial 104, [23, 29, 20], ⟨134, true, (56867/125000)⟩⟩]
def state75 : List Endpoint := [⟨134, true, (56867/125000)⟩, ⟨278, false, (305993/500000)⟩, ⟨269, false, (132951/250000)⟩, ⟨269, true, (91823/250000)⟩, ⟨278, true, (430499/1000000)⟩, ⟨128, true, (126047/250000)⟩, ⟨247, true, (207283/500000)⟩, ⟨124, true, (27653/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 113, [24, 91, 17], ⟨349, true, (434997/1000000)⟩⟩, ⟨.polynomial 107, [29, 36, 23], ⟨135, true, (99133/200000)⟩⟩, ⟨.polynomial 91, [66, 89, 24], ⟨145, true, (190129/500000)⟩⟩, ⟨.polynomial 53, [25, 21, 23], ⟨158, true, (517123/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (309871/500000)⟩⟩, ⟨.polynomial 56, [5], ⟨145, false, (68133/125000)⟩⟩, ⟨.polynomial 108, [4], ⟨345, false, (100867/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [88, 106, 112, 36, 64, 43, 94], ⟨167, true, (27979/250000)⟩⟩]
def state76 : List Endpoint := [⟨167, true, (27979/250000)⟩, ⟨345, false, (100867/200000)⟩, ⟨145, false, (68133/125000)⟩, ⟨134, false, (309871/500000)⟩, ⟨158, true, (517123/1000000)⟩, ⟨145, true, (190129/500000)⟩, ⟨135, true, (99133/200000)⟩, ⟨349, true, (434997/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 36, 111, 41, 112, 101, 97], ⟨478, true, (65587/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 34, 65, 112, 111, 94, 53], ⟨179, true, (132763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [18, 92, 50, 66, 23, 73, 98], ⟨457, true, (4341/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [22, 65, 112, 67, 24, 0, 100], ⟨456, true, (183691/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [23, 66, 113, 68, 22, 30], ⟨568, true, (23607/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [90, 32, 22, 114, 91, 51], ⟨56, false, (282627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 33, 23, 115, 121, 114, 63], ⟨236, true, (63943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [92, 49, 55, 70, 122, 115, 64], ⟨237, true, (239617/1000000)⟩⟩]
def state77 : List Endpoint := [⟨237, true, (239617/1000000)⟩, ⟨236, true, (63943/500000)⟩, ⟨56, false, (282627/500000)⟩, ⟨568, true, (23607/125000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨457, true, (4341/25000)⟩, ⟨179, true, (132763/1000000)⟩, ⟨478, true, (65587/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨237, true, (239617/1000000)⟩, ⟨236, true, (63943/500000)⟩, ⟨56, false, (282627/500000)⟩, ⟨568, true, (23607/125000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨457, true, (4341/25000)⟩, ⟨179, true, (132763/1000000)⟩, ⟨478, true, (65587/500000)⟩, ⟨167, true, (27979/250000)⟩, ⟨345, false, (100867/200000)⟩, ⟨145, false, (68133/125000)⟩, ⟨134, false, (309871/500000)⟩, ⟨158, true, (517123/1000000)⟩, ⟨349, true, (434997/1000000)⟩, ⟨134, true, (56867/125000)⟩, ⟨278, false, (305993/500000)⟩, ⟨269, false, (132951/250000)⟩, ⟨269, true, (91823/250000)⟩, ⟨278, true, (430499/1000000)⟩, ⟨128, true, (126047/250000)⟩, ⟨247, true, (207283/500000)⟩, ⟨124, true, (27653/50000)⟩, ⟨69, false, (576837/1000000)⟩, ⟨58, true, (144693/200000)⟩, ⟨56, true, (97869/250000)⟩, ⟨35, true, (569731/1000000)⟩, ⟨25, true, (192457/500000)⟩, ⟨24, true, (358873/1000000)⟩, ⟨469, true, (57049/250000)⟩, ⟨578, true, (119809/500000)⟩, ⟨689, true, (103329/500000)⟩, ⟨178, true, (32167/200000)⟩, ⟨146, true, (37381/200000)⟩, ⟨157, true, (11667/100000)⟩, ⟨47, true, (205629/1000000)⟩, ⟨346, true, (113801/1000000)⟩, ⟨267, true, (45323/250000)⟩, ⟨136, true, (15423/100000)⟩, ⟨268, true, (138033/1000000)⟩, ⟨126, true, (54631/200000)⟩, ⟨789, true, (171509/1000000)⟩, ⟨137, true, (199103/1000000)⟩, ⟨59, true, (2729/25000)⟩, ⟨148, true, (40913/200000)⟩, ⟨79, true, (33023/250000)⟩, ⟨248, true, (15367/125000)⟩, ⟨378, true, (334653/1000000)⟩, ⟨18, true, (204497/500000)⟩, ⟨467, true, (70137/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 46, 47, 48, 50, 51, 54, 55, 56, 58, 62, 67, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 48, 36, 77, 78, 71, 46], ⟨368, true, (32661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [50, 49, 37, 78, 74, 67, 63], ⟨569, true, (136703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [56, 30, 19, 79, 56], ⟨469, false, (416203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [56, 64, 41, 42, 23, 68, 10], ⟨467, true, (14121/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [20, 64, 76, 40, 80, 32], ⟨479, true, (16127/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [57, 35, 22, 43, 89, 52, 85], ⟨16, true, (28177/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 46, 78, 24, 90, 53, 86], ⟨17, true, (1977/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 40, 72, 12, 34, 33, 91], ⟨27, true, (49929/250000)⟩⟩]
def state78 : List Endpoint := [⟨27, true, (49929/250000)⟩, ⟨17, true, (1977/15625)⟩, ⟨16, true, (28177/125000)⟩, ⟨479, true, (16127/100000)⟩, ⟨467, true, (14121/100000)⟩, ⟨469, false, (416203/1000000)⟩, ⟨569, true, (136703/1000000)⟩, ⟨368, true, (32661/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 41, 73, 13, 91, 32, 2], ⟨67, true, (18611/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 42, 74, 14, 91, 32, 56], ⟨78, true, (396247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 43, 75, 15, 19, 21], ⟨347, false, (467397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 17, 6, 76, 75, 72, 41], ⟨678, true, (22371/200000)⟩⟩, ⟨.polynomial 58, [4, 93, 86], ⟨25, true, (96429/250000)⟩⟩, ⟨.polynomial 59, [47, 57, 8], ⟨49, true, (498991/1000000)⟩⟩, ⟨.polynomial 60, [95, 4, 43], ⟨58, true, (145773/200000)⟩⟩, ⟨.polynomial 60, [71, 96, 5], ⟨578, false, (24203/62500)⟩⟩]
def state79 : List Endpoint := [⟨578, false, (24203/62500)⟩, ⟨58, true, (145773/200000)⟩, ⟨49, true, (498991/1000000)⟩, ⟨25, true, (96429/250000)⟩, ⟨678, true, (22371/200000)⟩, ⟨347, false, (467397/1000000)⟩, ⟨78, true, (396247/1000000)⟩, ⟨67, true, (18611/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 61, [10, 95, 77], ⟨18, true, (51427/125000)⟩⟩, ⟨.polynomial 62, [8, 61, 77], ⟨69, true, (205601/500000)⟩⟩, ⟨.polynomial 0, [97, 0, 48], ⟨89, true, (35543/50000)⟩⟩, ⟨.polynomial 92, [19, 91, 87], ⟨239, true, (425617/1000000)⟩⟩, ⟨.polynomial 63, [97, 56, 16], ⟨247, true, (207751/500000)⟩⟩, ⟨.polynomial 65, [96, 59, 24], ⟨258, true, (419889/1000000)⟩⟩, ⟨.polynomial 66, [57, 92, 18], ⟨347, true, (348011/1000000)⟩⟩, ⟨.polynomial 93, [60, 22, 84], ⟨138, true, (188937/500000)⟩⟩]
def state80 : List Endpoint := [⟨138, true, (188937/500000)⟩, ⟨347, true, (348011/1000000)⟩, ⟨258, true, (419889/1000000)⟩, ⟨247, true, (207751/500000)⟩, ⟨239, true, (425617/1000000)⟩, ⟨89, true, (35543/50000)⟩, ⟨69, true, (205601/500000)⟩, ⟨18, true, (51427/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 68, [65, 92, 30], ⟨139, true, (212433/500000)⟩⟩, ⟨.polynomial 69, [95, 24, 13], ⟨378, true, (335499/1000000)⟩⟩, ⟨.polynomial 70, [25, 95, 56], ⟨389, true, (215151/500000)⟩⟩, ⟨.polynomial 98, [32, 92, 60], ⟨145, true, (38331/100000)⟩⟩, ⟨.polynomial 1, [93, 23, 34], ⟨149, true, (387033/1000000)⟩⟩, ⟨.polynomial 72, [37, 35, 89], ⟨169, true, (337679/1000000)⟩⟩, ⟨.polynomial 73, [61, 36, 70], ⟨189, true, (465107/1000000)⟩⟩, ⟨.polynomial 112, [113, 111, 17, 14, 86], ⟨14, true, (263823/1000000)⟩⟩]
def state81 : List Endpoint := [⟨14, true, (263823/1000000)⟩, ⟨189, true, (465107/1000000)⟩, ⟨169, true, (337679/1000000)⟩, ⟨149, true, (387033/1000000)⟩, ⟨145, true, (38331/100000)⟩, ⟨389, true, (215151/500000)⟩, ⟨378, true, (335499/1000000)⟩, ⟨139, true, (212433/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 4, [17, 112, 74, 15, 87], ⟨15, true, (64287/500000)⟩⟩, ⟨.polynomial 74, [111, 109, 13, 78, 85], ⟨234, true, (133333/1000000)⟩⟩, ⟨.polynomial 105, [0, 77, 55, 105, 45], ⟨248, true, (31751/250000)⟩⟩, ⟨.polynomial 10, [20, 101, 77, 102, 92], ⟨589, true, (112951/1000000)⟩⟩, ⟨.polynomial 76, [119, 53, 18, 113, 33], ⟨26, true, (173953/1000000)⟩⟩, ⟨.polynomial 99, [118, 77, 27, 99, 21], ⟨79, true, (2727/20000)⟩⟩, ⟨.polynomial 77, [120, 50, 21, 105, 94], ⟨148, true, (10413/50000)⟩⟩, ⟨.polynomial 13, [121, 3, 20, 106, 95], ⟨489, true, (111379/1000000)⟩⟩]
def state82 : List Endpoint := [⟨489, true, (111379/1000000)⟩, ⟨148, true, (10413/50000)⟩, ⟨79, true, (2727/20000)⟩, ⟨26, true, (173953/1000000)⟩, ⟨589, true, (112951/1000000)⟩, ⟨248, true, (31751/250000)⟩, ⟨234, true, (133333/1000000)⟩, ⟨15, true, (64287/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 17, [120, 4, 21, 103, 90], ⟨59, true, (22207/200000)⟩⟩, ⟨.polynomial 82, [62, 122, 106, 28, 20, 8, 98], ⟨127, true, (101977/500000)⟩⟩, ⟨.polynomial 20, [56, 123, 107, 67, 19, 9, 99], ⟨137, true, (40591/200000)⟩⟩, ⟨.polynomial 100, [31, 2, 73, 124, 103, 28, 45], ⟨789, true, (175891/1000000)⟩⟩, ⟨.polynomial 83, [122, 6, 17, 36, 24, 34, 96], ⟨37, true, (9529/31250)⟩⟩, ⟨.polynomial 85, [28, 62, 14, 8, 125, 83, 100], ⟨126, true, (55871/200000)⟩⟩, ⟨.polynomial 95, [7, 47, 22, 123, 117, 0, 57], ⟨268, true, (177/1250)⟩⟩, ⟨.polynomial 110, [17, 125, 116, 66, 22, 0, 99], ⟨136, true, (39491/250000)⟩⟩]
def state83 : List Endpoint := [⟨136, true, (39491/250000)⟩, ⟨268, true, (177/1250)⟩, ⟨126, true, (55871/200000)⟩, ⟨37, true, (9529/31250)⟩, ⟨789, true, (175891/1000000)⟩, ⟨137, true, (40591/200000)⟩, ⟨127, true, (101977/500000)⟩, ⟨59, true, (22207/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨136, true, (39491/250000)⟩, ⟨268, true, (177/1250)⟩, ⟨126, true, (55871/200000)⟩, ⟨37, true, (9529/31250)⟩, ⟨789, true, (175891/1000000)⟩, ⟨137, true, (40591/200000)⟩, ⟨127, true, (101977/500000)⟩, ⟨59, true, (22207/200000)⟩, ⟨489, true, (111379/1000000)⟩, ⟨148, true, (10413/50000)⟩, ⟨79, true, (2727/20000)⟩, ⟨589, true, (112951/1000000)⟩, ⟨248, true, (31751/250000)⟩, ⟨14, true, (263823/1000000)⟩, ⟨189, true, (465107/1000000)⟩, ⟨169, true, (337679/1000000)⟩, ⟨149, true, (387033/1000000)⟩, ⟨145, true, (38331/100000)⟩, ⟨389, true, (215151/500000)⟩, ⟨378, true, (335499/1000000)⟩, ⟨139, true, (212433/500000)⟩, ⟨258, true, (419889/1000000)⟩, ⟨239, true, (425617/1000000)⟩, ⟨89, true, (35543/50000)⟩, ⟨18, true, (51427/125000)⟩, ⟨58, true, (145773/200000)⟩, ⟨49, true, (498991/1000000)⟩, ⟨25, true, (96429/250000)⟩, ⟨678, true, (22371/200000)⟩, ⟨347, false, (467397/1000000)⟩, ⟨78, true, (396247/1000000)⟩, ⟨67, true, (18611/100000)⟩, ⟨17, true, (1977/15625)⟩, ⟨16, true, (28177/125000)⟩, ⟨479, true, (16127/100000)⟩, ⟨467, true, (14121/100000)⟩, ⟨569, true, (136703/1000000)⟩, ⟨368, true, (32661/250000)⟩, ⟨237, true, (239617/1000000)⟩, ⟨56, false, (282627/500000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨457, true, (4341/25000)⟩, ⟨478, true, (65587/500000)⟩, ⟨145, false, (68133/125000)⟩, ⟨134, false, (309871/500000)⟩, ⟨349, true, (434997/1000000)⟩, ⟨278, false, (305993/500000)⟩, ⟨269, true, (91823/250000)⟩, ⟨124, true, (27653/50000)⟩, ⟨69, false, (576837/1000000)⟩, ⟨24, true, (358873/1000000)⟩, ⟨469, true, (57049/250000)⟩, ⟨578, true, (119809/500000)⟩, ⟨146, true, (37381/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 50, 52, 53, 55, 58, 59, 61, 63, 65, 69, 70, 75, 76, 77, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 111, [50, 75, 82, 3, 88, 38, 29], ⟨26, true, (44939/250000)⟩⟩, ⟨.polynomial 25, [22, 74, 12, 39, 79, 20, 58], ⟨357, true, (11389/62500)⟩⟩, ⟨.polynomial 27, [29, 72, 81, 15, 88, 50, 45], ⟨27, true, (20519/100000)⟩⟩, ⟨.polynomial 30, [68, 51, 80, 56, 50, 73, 59], ⟨267, true, (91843/500000)⟩⟩, ⟨.polynomial 101, [69, 21, 71, 57, 40, 74, 60], ⟨567, true, (14659/125000)⟩⟩, ⟨.polynomial 86, [88, 56, 23, 87, 27, 74, 62], ⟨346, true, (115029/1000000)⟩⟩, ⟨.polynomial 31, [30, 40, 29, 76, 91, 48, 61], ⟨47, true, (209649/1000000)⟩⟩, ⟨.polynomial 87, [31, 74, 21, 93, 92, 59, 67], ⟨157, true, (118427/1000000)⟩⟩]
def state84 : List Endpoint := [⟨157, true, (118427/1000000)⟩, ⟨47, true, (209649/1000000)⟩, ⟨346, true, (115029/1000000)⟩, ⟨567, true, (14659/125000)⟩, ⟨267, true, (91843/500000)⟩, ⟨27, true, (20519/100000)⟩, ⟨357, true, (11389/62500)⟩, ⟨26, true, (44939/250000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 88, [95, 23, 16, 41, 34, 74, 68], ⟨146, true, (189077/1000000)⟩⟩, ⟨.polynomial 32, [81, 41, 34, 79, 96, 1, 71], ⟨178, true, (163177/1000000)⟩⟩, ⟨.polynomial 89, [26, 47, 30, 79, 55, 76, 54], ⟨689, true, (210621/1000000)⟩⟩, ⟨.polynomial 36, [97, 0, 41, 47, 36, 76, 60], ⟨578, true, (245373/1000000)⟩⟩, ⟨.polynomial 102, [94, 16, 59, 54, 93, 40, 58], ⟨469, true, (2323/10000)⟩⟩, ⟨.polynomial 38, [12, 101, 95], ⟨24, true, (91439/250000)⟩⟩, ⟨.polynomial 39, [11, 100, 93], ⟨25, true, (39119/100000)⟩⟩, ⟨.polynomial 40, [18, 101, 13], ⟨35, true, (72519/125000)⟩⟩]
def state85 : List Endpoint := [⟨35, true, (72519/125000)⟩, ⟨25, true, (39119/100000)⟩, ⟨24, true, (91439/250000)⟩, ⟨469, true, (2323/10000)⟩, ⟨578, true, (245373/1000000)⟩, ⟨689, true, (210621/1000000)⟩, ⟨178, true, (163177/1000000)⟩, ⟨146, true, (189077/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 41, [9, 102, 57], ⟨45, true, (476289/1000000)⟩⟩, ⟨.polynomial 43, [103, 48, 12], ⟨56, true, (198191/500000)⟩⟩, ⟨.polynomial 96, [104, 79, 6], ⟨78, false, (269061/500000)⟩⟩, ⟨.polynomial 96, [105, 49, 7], ⟨58, true, (36731/50000)⟩⟩, ⟨.polynomial 46, [51, 30, 85], ⟨69, true, (20773/50000)⟩⟩, ⟨.polynomial 47, [105, 81, 10], ⟨69, false, (286437/500000)⟩⟩, ⟨.polynomial 90, [104, 24, 13], ⟨124, true, (70179/125000)⟩⟩, ⟨.polynomial 49, [105, 19, 58], ⟨247, true, (52237/125000)⟩⟩]
def state86 : List Endpoint := [⟨247, true, (52237/125000)⟩, ⟨124, true, (70179/125000)⟩, ⟨69, false, (286437/500000)⟩, ⟨69, true, (20773/50000)⟩, ⟨58, true, (36731/50000)⟩, ⟨78, false, (269061/500000)⟩, ⟨56, true, (198191/500000)⟩, ⟨45, true, (476289/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 106, [26, 25, 90], ⟨128, true, (102791/200000)⟩⟩, ⟨.polynomial 50, [21, 26, 53], ⟨278, true, (437141/1000000)⟩⟩, ⟨.polynomial 51, [22, 103, 91], ⟨269, true, (184843/500000)⟩⟩, ⟨.polynomial 103, [28, 84, 16], ⟨269, false, (262137/500000)⟩⟩, ⟨.polynomial 97, [105, 85, 32], ⟨278, false, (151901/250000)⟩⟩, ⟨.polynomial 104, [23, 29, 20], ⟨134, true, (46207/100000)⟩⟩, ⟨.polynomial 113, [24, 104, 17], ⟨349, true, (440329/1000000)⟩⟩, ⟨.polynomial 107, [29, 36, 23], ⟨135, true, (251803/500000)⟩⟩]
def state87 : List Endpoint := [⟨135, true, (251803/500000)⟩, ⟨349, true, (440329/1000000)⟩, ⟨134, true, (46207/100000)⟩, ⟨278, false, (151901/250000)⟩, ⟨269, false, (262137/500000)⟩, ⟨269, true, (184843/500000)⟩, ⟨278, true, (437141/1000000)⟩, ⟨128, true, (102791/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 91, [73, 102, 24], ⟨145, true, (385067/1000000)⟩⟩, ⟨.polynomial 53, [25, 21, 23], ⟨158, true, (526977/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨134, false, (614933/1000000)⟩⟩, ⟨.polynomial 56, [5], ⟨145, false, (53793/100000)⟩⟩, ⟨.polynomial 108, [4], ⟨345, false, (248197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [101, 119, 125, 36, 69, 43, 107], ⟨167, true, (112473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [101, 36, 124, 41, 125, 114, 110], ⟨478, true, (131669/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [78, 34, 70, 125, 124, 107, 54], ⟨179, true, (16657/125000)⟩⟩]
def state88 : List Endpoint := [⟨179, true, (16657/125000)⟩, ⟨478, true, (131669/1000000)⟩, ⟨167, true, (112473/1000000)⟩, ⟨345, false, (248197/500000)⟩, ⟨145, false, (53793/100000)⟩, ⟨134, false, (614933/1000000)⟩, ⟨158, true, (526977/1000000)⟩, ⟨145, true, (385067/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨179, true, (16657/125000)⟩, ⟨478, true, (131669/1000000)⟩, ⟨167, true, (112473/1000000)⟩, ⟨345, false, (248197/500000)⟩, ⟨145, false, (53793/100000)⟩, ⟨134, false, (614933/1000000)⟩, ⟨158, true, (526977/1000000)⟩, ⟨349, true, (440329/1000000)⟩, ⟨134, true, (46207/100000)⟩, ⟨278, false, (151901/250000)⟩, ⟨269, false, (262137/500000)⟩, ⟨269, true, (184843/500000)⟩, ⟨278, true, (437141/1000000)⟩, ⟨128, true, (102791/200000)⟩, ⟨247, true, (52237/125000)⟩, ⟨124, true, (70179/125000)⟩, ⟨69, false, (286437/500000)⟩, ⟨69, true, (20773/50000)⟩, ⟨58, true, (36731/50000)⟩, ⟨78, false, (269061/500000)⟩, ⟨56, true, (198191/500000)⟩, ⟨45, true, (476289/1000000)⟩, ⟨35, true, (72519/125000)⟩, ⟨25, true, (39119/100000)⟩, ⟨24, true, (91439/250000)⟩, ⟨469, true, (2323/10000)⟩, ⟨578, true, (245373/1000000)⟩, ⟨689, true, (210621/1000000)⟩, ⟨178, true, (163177/1000000)⟩, ⟨146, true, (189077/1000000)⟩, ⟨157, true, (118427/1000000)⟩, ⟨47, true, (209649/1000000)⟩, ⟨346, true, (115029/1000000)⟩, ⟨267, true, (91843/500000)⟩, ⟨27, true, (20519/100000)⟩, ⟨26, true, (44939/250000)⟩, ⟨136, true, (39491/250000)⟩, ⟨268, true, (177/1250)⟩, ⟨126, true, (55871/200000)⟩, ⟨789, true, (175891/1000000)⟩, ⟨137, true, (40591/200000)⟩, ⟨59, true, (22207/200000)⟩, ⟨148, true, (10413/50000)⟩, ⟨79, true, (2727/20000)⟩, ⟨248, true, (31751/250000)⟩, ⟨378, true, (335499/1000000)⟩, ⟨239, true, (425617/1000000)⟩, ⟨18, true, (51427/125000)⟩, ⟨678, true, (22371/200000)⟩, ⟨78, true, (396247/1000000)⟩, ⟨67, true, (18611/100000)⟩, ⟨467, true, (14121/100000)⟩, ⟨456, true, (183691/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 44, 45, 47, 49, 50, 52, 59, 62, 64, 68, 70, 71, 75, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [16, 63, 43, 50, 21, 52, 69], ⟨457, true, (22101/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [20, 49, 83, 51, 22, 0, 71], ⟨456, true, (37431/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [21, 50, 84, 52, 20, 28], ⟨568, true, (39021/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [62, 30, 20, 85, 63, 44], ⟨56, false, (140273/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 31, 21, 86, 92, 85, 50], ⟨236, true, (32073/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 44, 48, 54, 93, 86, 51], ⟨237, true, (24337/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [59, 57, 39, 86, 87, 80, 51], ⟨368, true, (16347/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [60, 58, 40, 87, 83, 76, 72], ⟨569, true, (27399/200000)⟩⟩]
def state89 : List Endpoint := [⟨569, true, (27399/200000)⟩, ⟨368, true, (16347/125000)⟩, ⟨237, true, (24337/100000)⟩, ⟨236, true, (32073/250000)⟩, ⟨56, false, (140273/250000)⟩, ⟨568, true, (39021/200000)⟩, ⟨456, true, (37431/200000)⟩, ⟨457, true, (22101/125000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 72, 45, 46, 22, 76, 9], ⟨467, true, (35507/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [19, 72, 84, 42, 88, 34], ⟨479, true, (82157/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 37, 21, 47, 97, 57, 93], ⟨16, true, (2273/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [67, 50, 86, 23, 98, 58, 94], ⟨17, true, (25357/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [68, 51, 87, 24, 56, 70], ⟨247, false, (37133/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [17, 43, 81, 12, 99, 33, 2], ⟨67, true, (23699/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 44, 82, 13, 99, 32, 61], ⟨78, true, (100323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 45, 83, 14, 18, 20], ⟨347, false, (22953/50000)⟩⟩]
def state90 : List Endpoint := [⟨347, false, (22953/50000)⟩, ⟨78, true, (100323/250000)⟩, ⟨67, true, (23699/125000)⟩, ⟨247, false, (37133/62500)⟩, ⟨17, true, (25357/200000)⟩, ⟨16, true, (2273/10000)⟩, ⟨479, true, (82157/500000)⟩, ⟨467, true, (35507/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 16, 6, 84, 83, 80, 43], ⟨678, true, (1758/15625)⟩⟩, ⟨.polynomial 59, [48, 60, 7], ⟨49, true, (510313/1000000)⟩⟩, ⟨.polynomial 60, [102, 3, 44], ⟨58, true, (147933/200000)⟩⟩, ⟨.polynomial 60, [79, 103, 4], ⟨578, false, (382203/1000000)⟩⟩, ⟨.polynomial 61, [9, 102, 84], ⟨18, true, (4133/10000)⟩⟩, ⟨.polynomial 62, [7, 64, 84], ⟨69, true, (209471/500000)⟩⟩, ⟨.polynomial 0, [104, 0, 49], ⟨89, true, (722563/1000000)⟩⟩, ⟨.polynomial 92, [17, 98, 94], ⟨239, true, (42937/100000)⟩⟩]
def state91 : List Endpoint := [⟨239, true, (42937/100000)⟩, ⟨89, true, (722563/1000000)⟩, ⟨69, true, (209471/500000)⟩, ⟨18, true, (4133/10000)⟩, ⟨578, false, (382203/1000000)⟩, ⟨58, true, (147933/200000)⟩, ⟨49, true, (510313/1000000)⟩, ⟨678, true, (1758/15625)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 63, [104, 57, 15], ⟨247, true, (209357/500000)⟩⟩, ⟨.polynomial 64, [105, 36, 50], ⟨249, true, (347493/500000)⟩⟩, ⟨.polynomial 65, [104, 63, 23], ⟨258, true, (85941/200000)⟩⟩, ⟨.polynomial 66, [59, 100, 18], ⟨347, true, (350057/1000000)⟩⟩, ⟨.polynomial 93, [64, 21, 92], ⟨138, true, (19087/50000)⟩⟩, ⟨.polynomial 68, [69, 100, 29], ⟨139, true, (429211/1000000)⟩⟩, ⟨.polynomial 69, [103, 23, 13], ⟨378, true, (10509/31250)⟩⟩, ⟨.polynomial 70, [24, 103, 58], ⟨389, true, (434397/1000000)⟩⟩]
def state92 : List Endpoint := [⟨389, true, (434397/1000000)⟩, ⟨378, true, (10509/31250)⟩, ⟨139, true, (429211/1000000)⟩, ⟨138, true, (19087/50000)⟩, ⟨347, true, (350057/1000000)⟩, ⟨258, true, (85941/200000)⟩, ⟨249, true, (347493/500000)⟩, ⟨247, true, (209357/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 98, [31, 100, 62], ⟨145, true, (77647/200000)⟩⟩, ⟨.polynomial 1, [101, 23, 33], ⟨149, true, (39057/100000)⟩⟩, ⟨.polynomial 72, [36, 34, 97], ⟨169, true, (338729/1000000)⟩⟩, ⟨.polynomial 73, [63, 35, 74], ⟨189, true, (118081/250000)⟩⟩, ⟨.polynomial 112, [121, 119, 18, 15, 95], ⟨14, true, (54047/200000)⟩⟩, ⟨.polynomial 4, [18, 120, 78, 16, 96], ⟨15, true, (130839/1000000)⟩⟩, ⟨.polynomial 74, [119, 12, 14, 82, 94], ⟨234, true, (33989/250000)⟩⟩, ⟨.polynomial 105, [0, 81, 54, 113, 44], ⟨248, true, (130953/1000000)⟩⟩]
def state93 : List Endpoint := [⟨248, true, (130953/1000000)⟩, ⟨234, true, (33989/250000)⟩, ⟨15, true, (130839/1000000)⟩, ⟨14, true, (54047/200000)⟩, ⟨189, true, (118081/250000)⟩, ⟨169, true, (338729/1000000)⟩, ⟨149, true, (39057/100000)⟩, ⟨145, true, (77647/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨248, true, (130953/1000000)⟩, ⟨15, true, (130839/1000000)⟩, ⟨14, true, (54047/200000)⟩, ⟨189, true, (118081/250000)⟩, ⟨169, true, (338729/1000000)⟩, ⟨149, true, (39057/100000)⟩, ⟨145, true, (77647/200000)⟩, ⟨389, true, (434397/1000000)⟩, ⟨378, true, (10509/31250)⟩, ⟨139, true, (429211/1000000)⟩, ⟨138, true, (19087/50000)⟩, ⟨347, true, (350057/1000000)⟩, ⟨258, true, (85941/200000)⟩, ⟨249, true, (347493/500000)⟩, ⟨247, true, (209357/500000)⟩, ⟨239, true, (42937/100000)⟩, ⟨89, true, (722563/1000000)⟩, ⟨69, true, (209471/500000)⟩, ⟨18, true, (4133/10000)⟩, ⟨578, false, (382203/1000000)⟩, ⟨58, true, (147933/200000)⟩, ⟨49, true, (510313/1000000)⟩, ⟨678, true, (1758/15625)⟩, ⟨347, false, (22953/50000)⟩, ⟨78, true, (100323/250000)⟩, ⟨67, true, (23699/125000)⟩, ⟨247, false, (37133/62500)⟩, ⟨17, true, (25357/200000)⟩, ⟨16, true, (2273/10000)⟩, ⟨467, true, (35507/250000)⟩, ⟨569, true, (27399/200000)⟩, ⟨368, true, (16347/125000)⟩, ⟨237, true, (24337/100000)⟩, ⟨236, true, (32073/250000)⟩, ⟨56, false, (140273/250000)⟩, ⟨456, true, (37431/200000)⟩, ⟨457, true, (22101/125000)⟩, ⟨179, true, (16657/125000)⟩, ⟨478, true, (131669/1000000)⟩, ⟨145, false, (53793/100000)⟩, ⟨134, false, (614933/1000000)⟩, ⟨158, true, (526977/1000000)⟩, ⟨349, true, (440329/1000000)⟩, ⟨134, true, (46207/100000)⟩, ⟨278, false, (151901/250000)⟩, ⟨269, false, (262137/500000)⟩, ⟨269, true, (184843/500000)⟩, ⟨128, true, (102791/200000)⟩, ⟨124, true, (70179/125000)⟩, ⟨69, false, (286437/500000)⟩, ⟨35, true, (72519/125000)⟩, ⟨25, true, (39119/100000)⟩, ⟨24, true, (91439/250000)⟩, ⟨469, true, (2323/10000)⟩, ⟨578, true, (245373/1000000)⟩, ⟨689, true, (210621/1000000)⟩, ⟨146, true, (189077/1000000)⟩, ⟨27, true, (20519/100000)⟩, ⟨26, true, (44939/250000)⟩, ⟨268, true, (177/1250)⟩, ⟨789, true, (175891/1000000)⟩, ⟨59, true, (22207/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 62, 63, 64, 65, 66, 67, 69, 74, 75, 77, 79, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 10, [20, 77, 61, 78, 69], ⟨589, true, (114659/1000000)⟩⟩, ⟨.polynomial 99, [91, 61, 25, 74, 20], ⟨79, true, (140443/1000000)⟩⟩, ⟨.polynomial 77, [93, 43, 20, 80, 70], ⟨148, true, (52899/250000)⟩⟩, ⟨.polynomial 13, [94, 2, 19, 81, 71], ⟨489, true, (28291/250000)⟩⟩, ⟨.polynomial 17, [93, 3, 20, 78, 66], ⟨59, true, (56421/500000)⟩⟩, ⟨.polynomial 80, [18, 76, 88, 58, 50], ⟨479, true, (164489/1000000)⟩⟩, ⟨.polynomial 82, [54, 96, 82, 57, 20, 7, 75], ⟨127, true, (103897/500000)⟩⟩, ⟨.polynomial 20, [50, 97, 83, 57, 18, 8, 76], ⟨137, true, (206851/1000000)⟩⟩]
def state94 : List Endpoint := [⟨137, true, (206851/1000000)⟩, ⟨127, true, (103897/500000)⟩, ⟨479, true, (164489/1000000)⟩, ⟨59, true, (56421/500000)⟩, ⟨489, true, (28291/250000)⟩, ⟨148, true, (52899/250000)⟩, ⟨79, true, (140443/1000000)⟩, ⟨589, true, (114659/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 100, [30, 3, 63, 98, 79, 28, 42], ⟨789, true, (36027/200000)⟩⟩, ⟨.polynomial 114, [96, 26, 16, 67, 24, 97, 73], ⟨36, true, (89549/500000)⟩⟩, ⟨.polynomial 83, [97, 8, 17, 67, 25, 34, 74], ⟨37, true, (313177/1000000)⟩⟩, ⟨.polynomial 85, [29, 57, 14, 69, 100, 70, 78], ⟨126, true, (286211/1000000)⟩⟩, ⟨.polynomial 95, [9, 45, 22, 98, 94, 0, 52], ⟨268, true, (72581/500000)⟩⟩, ⟨.polynomial 110, [17, 100, 93, 60, 22, 0, 77], ⟨136, true, (80779/500000)⟩⟩, ⟨.polynomial 111, [66, 95, 100, 3, 106, 46, 37], ⟨26, true, (186847/1000000)⟩⟩, ⟨.polynomial 25, [27, 94, 14, 47, 99, 23, 79], ⟨357, true, (7379/40000)⟩⟩]
def state95 : List Endpoint := [⟨357, true, (7379/40000)⟩, ⟨26, true, (186847/1000000)⟩, ⟨136, true, (80779/500000)⟩, ⟨268, true, (72581/500000)⟩, ⟨126, true, (286211/1000000)⟩, ⟨37, true, (313177/1000000)⟩, ⟨36, true, (89549/500000)⟩, ⟨789, true, (36027/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 27, [67, 92, 101, 18, 106, 64, 55], ⟨27, true, (211413/1000000)⟩⟩, ⟨.polynomial 30, [88, 65, 100, 73, 63, 93, 80], ⟨267, true, (23229/125000)⟩⟩, ⟨.polynomial 101, [89, 24, 91, 74, 48, 94, 81], ⟨567, true, (59249/500000)⟩⟩, ⟨.polynomial 86, [106, 72, 26, 105, 34, 94, 83], ⟨346, true, (116297/1000000)⟩⟩, ⟨.polynomial 31, [38, 14, 36, 96, 109, 58, 82], ⟨47, true, (106831/500000)⟩⟩, ⟨.polynomial 87, [39, 94, 24, 111, 110, 75, 88], ⟨157, true, (120003/1000000)⟩⟩, ⟨.polynomial 88, [113, 26, 18, 50, 43, 94, 89], ⟨146, true, (38263/200000)⟩⟩, ⟨.polynomial 32, [101, 50, 43, 99, 114, 1, 92], ⟨178, true, (33061/200000)⟩⟩]
def state96 : List Endpoint := [⟨178, true, (33061/200000)⟩, ⟨146, true, (38263/200000)⟩, ⟨157, true, (120003/1000000)⟩, ⟨47, true, (106831/500000)⟩, ⟨346, true, (116297/1000000)⟩, ⟨567, true, (59249/500000)⟩, ⟨267, true, (23229/125000)⟩, ⟨27, true, (211413/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨178, true, (33061/200000)⟩, ⟨146, true, (38263/200000)⟩, ⟨157, true, (120003/1000000)⟩, ⟨47, true, (106831/500000)⟩, ⟨346, true, (116297/1000000)⟩, ⟨567, true, (59249/500000)⟩, ⟨267, true, (23229/125000)⟩, ⟨27, true, (211413/1000000)⟩, ⟨357, true, (7379/40000)⟩, ⟨26, true, (186847/1000000)⟩, ⟨136, true, (80779/500000)⟩, ⟨268, true, (72581/500000)⟩, ⟨126, true, (286211/1000000)⟩, ⟨37, true, (313177/1000000)⟩, ⟨36, true, (89549/500000)⟩, ⟨789, true, (36027/200000)⟩, ⟨137, true, (206851/1000000)⟩, ⟨127, true, (103897/500000)⟩, ⟨59, true, (56421/500000)⟩, ⟨79, true, (140443/1000000)⟩, ⟨248, true, (130953/1000000)⟩, ⟨149, true, (39057/100000)⟩, ⟨378, true, (10509/31250)⟩, ⟨139, true, (429211/1000000)⟩, ⟨249, true, (347493/500000)⟩, ⟨239, true, (42937/100000)⟩, ⟨18, true, (4133/10000)⟩, ⟨58, true, (147933/200000)⟩, ⟨678, true, (1758/15625)⟩, ⟨78, true, (100323/250000)⟩, ⟨67, true, (23699/125000)⟩, ⟨247, false, (37133/62500)⟩, ⟨17, true, (25357/200000)⟩, ⟨467, true, (35507/250000)⟩, ⟨569, true, (27399/200000)⟩, ⟨368, true, (16347/125000)⟩, ⟨56, false, (140273/250000)⟩, ⟨456, true, (37431/200000)⟩, ⟨457, true, (22101/125000)⟩, ⟨179, true, (16657/125000)⟩, ⟨478, true, (131669/1000000)⟩, ⟨134, false, (614933/1000000)⟩, ⟨349, true, (440329/1000000)⟩, ⟨278, false, (151901/250000)⟩, ⟨269, true, (184843/500000)⟩, ⟨69, false, (286437/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52706729033/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 29, 32, 33, 37, 39, 42, 44, 46, 48, 49, 50, 51, 53, 54, 55, 58, 59, 60, 61, 62, 64, 66, 68, 70, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 89, [21, 35, 23, 59, 42, 56, 41], ⟨689, true, (214567/1000000)⟩⟩, ⟨.polynomial 36, [75, 0, 30, 35, 28, 56, 46], ⟨578, true, (31359/125000)⟩⟩, ⟨.polynomial 102, [72, 17, 46, 42, 26, 30, 45], ⟨469, true, (29547/125000)⟩⟩, ⟨.polynomial 38, [12, 79, 73], ⟨24, true, (372847/1000000)⟩⟩, ⟨.polynomial 39, [11, 78, 73], ⟨25, true, (397413/1000000)⟩⟩, ⟨.polynomial 115, [19, 81, 9], ⟨34, true, (77679/200000)⟩⟩, ⟨.polynomial 40, [19, 80, 14], ⟨35, true, (147663/250000)⟩⟩, ⟨.polynomial 41, [10, 81, 45], ⟨45, true, (48347/100000)⟩⟩]
def state97 : List Endpoint := [⟨45, true, (48347/100000)⟩, ⟨35, true, (147663/250000)⟩, ⟨34, true, (77679/200000)⟩, ⟨25, true, (397413/1000000)⟩, ⟨24, true, (372847/1000000)⟩, ⟨469, true, (29547/125000)⟩, ⟨578, true, (31359/125000)⟩, ⟨689, true, (214567/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 43, [82, 38, 13], ⟨56, true, (40109/100000)⟩⟩, ⟨.polynomial 96, [83, 61, 7], ⟨78, false, (532623/1000000)⟩⟩, ⟨.polynomial 96, [84, 39, 8], ⟨58, true, (186291/250000)⟩⟩, ⟨.polynomial 46, [41, 30, 66], ⟨69, true, (84607/200000)⟩⟩, ⟨.polynomial 47, [84, 63, 11], ⟨69, false, (17779/31250)⟩⟩, ⟨.polynomial 90, [83, 25, 14], ⟨124, true, (285263/500000)⟩⟩, ⟨.polynomial 49, [84, 20, 47], ⟨247, true, (21043/50000)⟩⟩, ⟨.polynomial 116, [85, 59, 12], ⟨249, true, (349531/500000)⟩⟩]
def state98 : List Endpoint := [⟨249, true, (349531/500000)⟩, ⟨247, true, (21043/50000)⟩, ⟨124, true, (285263/500000)⟩, ⟨69, false, (17779/31250)⟩, ⟨69, true, (84607/200000)⟩, ⟨58, true, (186291/250000)⟩, ⟨78, false, (532623/1000000)⟩, ⟨56, true, (40109/100000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 50, [22, 27, 44], ⟨278, true, (221753/500000)⟩⟩, ⟨.polynomial 51, [23, 84, 72], ⟨269, true, (46479/125000)⟩⟩, ⟨.polynomial 103, [29, 66, 17], ⟨269, false, (258383/500000)⟩⟩, ⟨.polynomial 97, [86, 67, 34], ⟨278, false, (3771/6250)⟩⟩, ⟨.polynomial 104, [24, 30, 21], ⟨134, true, (46917/100000)⟩⟩, ⟨.polynomial 113, [25, 85, 18], ⟨349, true, (445673/1000000)⟩⟩, ⟨.polynomial 107, [30, 38, 24], ⟨135, true, (511329/1000000)⟩⟩, ⟨.polynomial 91, [61, 83, 25], ⟨145, true, (389811/1000000)⟩⟩]
def state99 : List Endpoint := [⟨145, true, (389811/1000000)⟩, ⟨135, true, (511329/1000000)⟩, ⟨349, true, (445673/1000000)⟩, ⟨134, true, (46917/100000)⟩, ⟨278, false, (3771/6250)⟩, ⟨269, false, (258383/500000)⟩, ⟨269, true, (46479/125000)⟩, ⟨278, true, (221753/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 53, [26, 22, 24], ⟨158, true, (26809/50000)⟩⟩, ⟨.polynomial 54, [25, 64, 40], ⟨189, true, (59837/125000)⟩⟩, ⟨.polynomial 56, [2], ⟨134, false, (610189/1000000)⟩⟩, ⟨.polynomial 56, [6], ⟨145, false, (53083/100000)⟩⟩, ⟨.polynomial 108, [5], ⟨345, false, (488671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [83, 99, 105, 38, 61, 46, 89], ⟨167, true, (4521/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 35, 60, 104, 105, 92, 89], ⟨478, true, (132281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 29, 60, 105, 104, 89, 5], ⟨179, true, (33481/250000)⟩⟩]
def state100 : List Endpoint := [⟨179, true, (33481/250000)⟩, ⟨478, true, (132281/1000000)⟩, ⟨167, true, (4521/40000)⟩, ⟨345, false, (488671/1000000)⟩, ⟨145, false, (53083/100000)⟩, ⟨134, false, (610189/1000000)⟩, ⟨189, true, (59837/125000)⟩, ⟨158, true, (26809/50000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [19, 87, 51, 62, 24, 69, 93], ⟨457, true, (18007/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 61, 105, 63, 25, 0, 95], ⟨456, true, (95343/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [85, 33, 22, 106, 86, 52], ⟨56, false, (278477/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 34, 23, 107, 113, 106, 60], ⟨236, true, (12869/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [87, 51, 55, 65, 114, 107, 61], ⟨237, true, (123501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [68, 70, 43, 107, 108, 103, 59], ⟨368, true, (65541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [69, 71, 44, 108, 106, 99, 95], ⟨569, true, (137463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [88, 95, 50, 51, 24, 99, 8], ⟨467, true, (35721/250000)⟩⟩]
def state101 : List Endpoint := [⟨467, true, (35721/250000)⟩, ⟨569, true, (137463/1000000)⟩, ⟨368, true, (65541/500000)⟩, ⟨237, true, (123501/500000)⟩, ⟨236, true, (12869/100000)⟩, ⟨56, false, (278477/500000)⟩, ⟨456, true, (95343/500000)⟩, ⟨457, true, (18007/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨467, true, (35721/250000)⟩, ⟨569, true, (137463/1000000)⟩, ⟨368, true, (65541/500000)⟩, ⟨237, true, (123501/500000)⟩, ⟨236, true, (12869/100000)⟩, ⟨56, false, (278477/500000)⟩, ⟨456, true, (95343/500000)⟩, ⟨457, true, (18007/100000)⟩, ⟨179, true, (33481/250000)⟩, ⟨478, true, (132281/1000000)⟩, ⟨167, true, (4521/40000)⟩, ⟨345, false, (488671/1000000)⟩, ⟨145, false, (53083/100000)⟩, ⟨134, false, (610189/1000000)⟩, ⟨158, true, (26809/50000)⟩, ⟨349, true, (445673/1000000)⟩, ⟨134, true, (46917/100000)⟩, ⟨278, false, (3771/6250)⟩, ⟨269, false, (258383/500000)⟩, ⟨269, true, (46479/125000)⟩, ⟨278, true, (221753/500000)⟩, ⟨249, true, (349531/500000)⟩, ⟨124, true, (285263/500000)⟩, ⟨69, false, (17779/31250)⟩, ⟨58, true, (186291/250000)⟩, ⟨56, true, (40109/100000)⟩, ⟨35, true, (147663/250000)⟩, ⟨34, true, (77679/200000)⟩, ⟨25, true, (397413/1000000)⟩, ⟨24, true, (372847/1000000)⟩, ⟨469, true, (29547/125000)⟩, ⟨578, true, (31359/125000)⟩, ⟨689, true, (214567/1000000)⟩, ⟨178, true, (33061/200000)⟩, ⟨146, true, (38263/200000)⟩, ⟨157, true, (120003/1000000)⟩, ⟨47, true, (106831/500000)⟩, ⟨346, true, (116297/1000000)⟩, ⟨267, true, (23229/125000)⟩, ⟨27, true, (211413/1000000)⟩, ⟨26, true, (186847/1000000)⟩, ⟨136, true, (80779/500000)⟩, ⟨268, true, (72581/500000)⟩, ⟨789, true, (36027/200000)⟩, ⟨137, true, (206851/1000000)⟩, ⟨59, true, (56421/500000)⟩, ⟨79, true, (140443/1000000)⟩, ⟨248, true, (130953/1000000)⟩, ⟨18, true, (4133/10000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 55, 56, 58, 59, 60, 66, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [18, 56, 68, 38, 21, 30], ⟨479, true, (84173/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [52, 33, 20, 43, 78, 49, 74], ⟨16, true, (228879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 45, 70, 22, 79, 50, 75], ⟨17, true, (25397/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,4, true⟩, [54, 46, 71, 23, 50, 55], ⟨247, false, (117893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [16, 39, 65, 11, 80, 29, 2], ⟨67, true, (193069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [17, 40, 66, 12, 80, 29, 53], ⟨78, true, (101557/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 41, 67, 13, 17, 19], ⟨347, false, (112739/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 15, 6, 68, 67, 64, 39], ⟨678, true, (113167/1000000)⟩⟩]
def state102 : List Endpoint := [⟨678, true, (113167/1000000)⟩, ⟨347, false, (112739/250000)⟩, ⟨78, true, (101557/250000)⟩, ⟨67, true, (193069/1000000)⟩, ⟨247, false, (117893/200000)⟩, ⟨17, true, (25397/200000)⟩, ⟨16, true, (228879/1000000)⟩, ⟨479, true, (84173/500000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 59, [44, 54, 7], ⟨49, true, (522451/1000000)⟩⟩, ⟨.polynomial 60, [83, 3, 40], ⟨58, true, (7501/10000)⟩⟩, ⟨.polynomial 60, [64, 84, 4], ⟨578, false, (377267/1000000)⟩⟩, ⟨.polynomial 61, [9, 83, 68], ⟨18, true, (414879/1000000)⟩⟩, ⟨.polynomial 62, [7, 58, 68], ⟨69, true, (26657/62500)⟩⟩, ⟨.polynomial 0, [85, 0, 45], ⟨89, true, (734079/1000000)⟩⟩, ⟨.polynomial 92, [17, 82, 78], ⟨239, true, (216501/500000)⟩⟩, ⟨.polynomial 63, [85, 53, 15], ⟨247, true, (105429/250000)⟩⟩]
def state103 : List Endpoint := [⟨247, true, (105429/250000)⟩, ⟨239, true, (216501/500000)⟩, ⟨89, true, (734079/1000000)⟩, ⟨69, true, (26657/62500)⟩, ⟨18, true, (414879/1000000)⟩, ⟨578, false, (377267/1000000)⟩, ⟨58, true, (7501/10000)⟩, ⟨49, true, (522451/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 64, [86, 35, 46], ⟨249, true, (87651/125000)⟩⟩, ⟨.polynomial 66, [54, 83, 17], ⟨347, true, (352181/1000000)⟩⟩, ⟨.polynomial 93, [59, 20, 75], ⟨138, true, (9641/25000)⟩⟩, ⟨.polynomial 68, [63, 83, 27], ⟨139, true, (17351/40000)⟩⟩, ⟨.polynomial 69, [86, 22, 12], ⟨378, true, (337249/1000000)⟩⟩, ⟨.polynomial 70, [23, 86, 53], ⟨389, true, (438649/1000000)⟩⟩, ⟨.polynomial 1, [83, 21, 30], ⟨149, true, (39527/100000)⟩⟩, ⟨.polynomial 72, [33, 31, 79], ⟨169, true, (339949/1000000)⟩⟩]
def state104 : List Endpoint := [⟨169, true, (339949/1000000)⟩, ⟨149, true, (39527/100000)⟩, ⟨389, true, (438649/1000000)⟩, ⟨378, true, (337249/1000000)⟩, ⟨139, true, (17351/40000)⟩, ⟨138, true, (9641/25000)⟩, ⟨347, true, (352181/1000000)⟩, ⟨249, true, (87651/125000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 73, [57, 32, 67], ⟨189, true, (119841/250000)⟩⟩, ⟨.polynomial 112, [100, 98, 16, 13, 78], ⟨14, true, (276899/1000000)⟩⟩, ⟨.polynomial 4, [16, 99, 71, 14, 79], ⟨15, true, (133001/1000000)⟩⟩, ⟨.polynomial 117, [54, 88, 1, 9, 40], ⟨47, true, (54753/250000)⟩⟩, ⟨.polynomial 10, [18, 90, 73, 91, 83], ⟨589, true, (116309/1000000)⟩⟩, ⟨.polynomial 99, [103, 72, 23, 87, 18], ⟨79, true, (4517/31250)⟩⟩, ⟨.polynomial 77, [105, 44, 18, 93, 84], ⟨148, true, (214693/1000000)⟩⟩, ⟨.polynomial 13, [106, 2, 17, 94, 85], ⟨489, true, (114911/1000000)⟩⟩]
def state105 : List Endpoint := [⟨489, true, (114911/1000000)⟩, ⟨148, true, (214693/1000000)⟩, ⟨79, true, (4517/31250)⟩, ⟨589, true, (116309/1000000)⟩, ⟨47, true, (54753/250000)⟩, ⟨15, true, (133001/1000000)⟩, ⟨14, true, (276899/1000000)⟩, ⟨189, true, (119841/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 17, [105, 3, 18, 91, 81], ⟨59, true, (114617/1000000)⟩⟩, ⟨.polynomial 80, [16, 89, 101, 63, 51], ⟨479, true, (42183/250000)⟩⟩, ⟨.polynomial 82, [56, 108, 95, 62, 18, 7, 89], ⟨127, true, (211749/1000000)⟩⟩, ⟨.polynomial 20, [51, 109, 96, 61, 17, 8, 90], ⟨137, true, (21073/100000)⟩⟩, ⟨.polynomial 100, [28, 3, 68, 110, 92, 26, 41], ⟨789, true, (11523/62500)⟩⟩, ⟨.polynomial 83, [108, 7, 15, 76, 22, 31, 88], ⟨37, true, (321823/1000000)⟩⟩, ⟨.polynomial 85, [26, 57, 13, 78, 111, 80, 91], ⟨126, true, (293593/1000000)⟩⟩, ⟨.polynomial 95, [8, 43, 20, 109, 106, 0, 52], ⟨268, true, (74401/500000)⟩⟩]
def state106 : List Endpoint := [⟨268, true, (74401/500000)⟩, ⟨126, true, (293593/1000000)⟩, ⟨37, true, (321823/1000000)⟩, ⟨789, true, (11523/62500)⟩, ⟨137, true, (21073/100000)⟩, ⟨127, true, (211749/1000000)⟩, ⟨479, true, (42183/250000)⟩, ⟨59, true, (114617/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨268, true, (74401/500000)⟩, ⟨126, true, (293593/1000000)⟩, ⟨37, true, (321823/1000000)⟩, ⟨789, true, (11523/62500)⟩, ⟨137, true, (21073/100000)⟩, ⟨127, true, (211749/1000000)⟩, ⟨479, true, (42183/250000)⟩, ⟨59, true, (114617/1000000)⟩, ⟨489, true, (114911/1000000)⟩, ⟨79, true, (4517/31250)⟩, ⟨589, true, (116309/1000000)⟩, ⟨47, true, (54753/250000)⟩, ⟨14, true, (276899/1000000)⟩, ⟨189, true, (119841/250000)⟩, ⟨169, true, (339949/1000000)⟩, ⟨149, true, (39527/100000)⟩, ⟨389, true, (438649/1000000)⟩, ⟨378, true, (337249/1000000)⟩, ⟨139, true, (17351/40000)⟩, ⟨249, true, (87651/125000)⟩, ⟨239, true, (216501/500000)⟩, ⟨18, true, (414879/1000000)⟩, ⟨58, true, (7501/10000)⟩, ⟨49, true, (522451/1000000)⟩, ⟨678, true, (113167/1000000)⟩, ⟨347, false, (112739/250000)⟩, ⟨78, true, (101557/250000)⟩, ⟨67, true, (193069/1000000)⟩, ⟨247, false, (117893/200000)⟩, ⟨17, true, (25397/200000)⟩, ⟨16, true, (228879/1000000)⟩, ⟨467, true, (35721/250000)⟩, ⟨569, true, (137463/1000000)⟩, ⟨368, true, (65541/500000)⟩, ⟨237, true, (123501/500000)⟩, ⟨456, true, (95343/500000)⟩, ⟨457, true, (18007/100000)⟩, ⟨179, true, (33481/250000)⟩, ⟨478, true, (132281/1000000)⟩, ⟨167, true, (4521/40000)⟩, ⟨145, false, (53083/100000)⟩, ⟨134, false, (610189/1000000)⟩, ⟨349, true, (445673/1000000)⟩, ⟨278, false, (3771/6250)⟩, ⟨269, true, (46479/125000)⟩, ⟨124, true, (285263/500000)⟩, ⟨69, false, (17779/31250)⟩, ⟨25, true, (397413/1000000)⟩, ⟨24, true, (372847/1000000)⟩, ⟨469, true, (29547/125000)⟩, ⟨578, true, (31359/125000)⟩, ⟨146, true, (38263/200000)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 52, 53, 55, 57, 59, 62, 63, 68, 69, 70, 71, 74, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 111, [48, 67, 71, 2, 77, 34, 25], ⟨26, true, (194199/1000000)⟩⟩, ⟨.polynomial 27, [48, 63, 71, 13, 76, 46, 41], ⟨27, true, (54523/250000)⟩⟩, ⟨.polynomial 30, [59, 47, 71, 53, 46, 64, 54], ⟨267, true, (47017/250000)⟩⟩, ⟨.polynomial 86, [75, 52, 19, 74, 23, 64, 56], ⟨346, true, (58783/500000)⟩⟩, ⟨.polynomial 87, [25, 63, 17, 79, 78, 54, 58], ⟨157, true, (121501/1000000)⟩⟩, ⟨.polynomial 88, [81, 19, 13, 35, 28, 63, 59], ⟨146, true, (193651/1000000)⟩⟩, ⟨.polynomial 32, [70, 35, 28, 68, 82, 1, 62], ⟨178, true, (10459/62500)⟩⟩, ⟨.polynomial 34, [29, 64, 17, 34, 14, 31, 61], ⟨567, true, (120007/1000000)⟩⟩]
def state107 : List Endpoint := [⟨567, true, (120007/1000000)⟩, ⟨178, true, (10459/62500)⟩, ⟨146, true, (193651/1000000)⟩, ⟨157, true, (121501/1000000)⟩, ⟨346, true, (58783/500000)⟩, ⟨267, true, (47017/250000)⟩, ⟨27, true, (54523/250000)⟩, ⟨26, true, (194199/1000000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 89, [23, 41, 26, 69, 50, 66, 49], ⟨689, true, (4379/20000)⟩⟩, ⟨.polynomial 36, [84, 0, 35, 41, 31, 66, 55], ⟨578, true, (256557/1000000)⟩⟩, ⟨.polynomial 102, [81, 13, 54, 48, 29, 34, 53], ⟨469, true, (120729/500000)⟩⟩, ⟨.polynomial 38, [10, 88, 82], ⟨24, true, (380199/1000000)⟩⟩, ⟨.polynomial 39, [10, 87, 82], ⟨25, true, (101023/250000)⟩⟩, ⟨.polynomial 118, [15, 22, 78], ⟨39, true, (559367/1000000)⟩⟩, ⟨.polynomial 41, [25, 89, 50], ⟨45, true, (246041/500000)⟩⟩, ⟨.polynomial 96, [90, 70, 5], ⟨78, false, (263469/500000)⟩⟩]
def state108 : List Endpoint := [⟨78, false, (263469/500000)⟩, ⟨45, true, (246041/500000)⟩, ⟨39, true, (559367/1000000)⟩, ⟨25, true, (101023/250000)⟩, ⟨24, true, (380199/1000000)⟩, ⟨469, true, (120729/500000)⟩, ⟨578, true, (256557/1000000)⟩, ⟨689, true, (4379/20000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨78, false, (263469/500000)⟩, ⟨45, true, (246041/500000)⟩, ⟨39, true, (559367/1000000)⟩, ⟨25, true, (101023/250000)⟩, ⟨24, true, (380199/1000000)⟩, ⟨469, true, (120729/500000)⟩, ⟨578, true, (256557/1000000)⟩, ⟨689, true, (4379/20000)⟩, ⟨567, true, (120007/1000000)⟩, ⟨178, true, (10459/62500)⟩, ⟨146, true, (193651/1000000)⟩, ⟨157, true, (121501/1000000)⟩, ⟨346, true, (58783/500000)⟩, ⟨267, true, (47017/250000)⟩, ⟨268, true, (74401/500000)⟩, ⟨126, true, (293593/1000000)⟩, ⟨789, true, (11523/62500)⟩, ⟨137, true, (21073/100000)⟩, ⟨127, true, (211749/1000000)⟩, ⟨479, true, (42183/250000)⟩, ⟨79, true, (4517/31250)⟩, ⟨169, true, (339949/1000000)⟩, ⟨378, true, (337249/1000000)⟩, ⟨239, true, (216501/500000)⟩, ⟨18, true, (414879/1000000)⟩, ⟨678, true, (113167/1000000)⟩, ⟨78, true, (101557/250000)⟩, ⟨67, true, (193069/1000000)⟩, ⟨247, false, (117893/200000)⟩, ⟨467, true, (35721/250000)⟩, ⟨368, true, (65541/500000)⟩, ⟨456, true, (95343/500000)⟩, ⟨457, true, (18007/100000)⟩, ⟨179, true, (33481/250000)⟩, ⟨167, true, (4521/40000)⟩, ⟨269, true, (46479/125000)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 25, 30, 33, 36, 37, 40, 42, 43, 44, 47, 49, 51, 52, 53, 55, 60, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 96, [57, 26, 6], ⟨58, true, (151157/200000)⟩⟩, ⟨.polynomial 46, [28, 21, 41], ⟨69, true, (430613/1000000)⟩⟩, ⟨.polynomial 47, [57, 0, 9], ⟨89, true, (742563/1000000)⟩⟩, ⟨.polynomial 47, [58, 41, 10], ⟨69, false, (112909/200000)⟩⟩, ⟨.polynomial 116, [57, 39, 9], ⟨249, true, (70629/100000)⟩⟩, ⟨.polynomial 119, [57, 23, 16], ⟨125, true, (341/800)⟩⟩, ⟨.polynomial 106, [21, 20, 47], ⟨128, true, (107079/200000)⟩⟩, ⟨.polynomial 51, [20, 58, 47], ⟨269, true, (93517/250000)⟩⟩]
def state109 : List Endpoint := [⟨269, true, (93517/250000)⟩, ⟨128, true, (107079/200000)⟩, ⟨125, true, (341/800)⟩, ⟨249, true, (70629/100000)⟩, ⟨69, false, (112909/200000)⟩, ⟨89, true, (742563/1000000)⟩, ⟨69, true, (430613/1000000)⟩, ⟨58, true, (151157/200000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 103, [22, 0, 15], ⟨289, true, (37091/50000)⟩⟩, ⟨.polynomial 103, [23, 46, 16], ⟨269, false, (508743/1000000)⟩⟩, ⟨.polynomial 120, [22, 59, 39], ⟨347, true, (7069/20000)⟩⟩, ⟨.polynomial 121, [28, 58, 44], ⟨139, true, (218827/500000)⟩⟩, ⟨.polynomial 122, [42, 60, 19], ⟨389, true, (55379/125000)⟩⟩, ⟨.polynomial 91, [45, 58, 24], ⟨145, true, (394571/1000000)⟩⟩, ⟨.polynomial 52, [59, 33, 47], ⟨149, true, (49457/125000)⟩⟩, ⟨.polynomial 123, [26, 23, 49], ⟨156, true, (354533/1000000)⟩⟩]
def state110 : List Endpoint := [⟨156, true, (354533/1000000)⟩, ⟨149, true, (49457/125000)⟩, ⟨145, true, (394571/1000000)⟩, ⟨389, true, (55379/125000)⟩, ⟨139, true, (218827/500000)⟩, ⟨347, true, (7069/20000)⟩, ⟨269, false, (508743/1000000)⟩, ⟨289, true, (37091/50000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 54, [25, 49, 32], ⟨189, true, (121409/250000)⟩⟩, ⟨.polynomial 56, [3], ⟨134, false, (605429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 24, 44, 75, 74, 61, 1], ⟨179, true, (6733/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [15, 59, 39, 46, 20, 50, 65], ⟨457, true, (183753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [20, 45, 75, 47, 19, 26], ⟨568, true, (41519/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 28, 19, 76, 81, 75, 44], ⟨236, true, (5163/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 51, 35, 75, 76, 72, 44], ⟨368, true, (26307/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,9, false⟩, [13, 63, 74, 36, 18, 28], ⟨479, true, (173251/1000000)⟩⟩]
def state111 : List Endpoint := [⟨479, true, (173251/1000000)⟩, ⟨368, true, (26307/200000)⟩, ⟨236, true, (5163/40000)⟩, ⟨568, true, (41519/200000)⟩, ⟨457, true, (183753/1000000)⟩, ⟨179, true, (6733/50000)⟩, ⟨134, false, (605429/1000000)⟩, ⟨189, true, (121409/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨479, true, (173251/1000000)⟩, ⟨368, true, (26307/200000)⟩, ⟨236, true, (5163/40000)⟩, ⟨568, true, (41519/200000)⟩, ⟨457, true, (183753/1000000)⟩, ⟨179, true, (6733/50000)⟩, ⟨134, false, (605429/1000000)⟩, ⟨156, true, (354533/1000000)⟩, ⟨149, true, (49457/125000)⟩, ⟨389, true, (55379/125000)⟩, ⟨139, true, (218827/500000)⟩, ⟨347, true, (7069/20000)⟩, ⟨289, true, (37091/50000)⟩, ⟨128, true, (107079/200000)⟩, ⟨125, true, (341/800)⟩, ⟨249, true, (70629/100000)⟩, ⟨89, true, (742563/1000000)⟩, ⟨69, true, (430613/1000000)⟩, ⟨58, true, (151157/200000)⟩, ⟨39, true, (559367/1000000)⟩, ⟨25, true, (101023/250000)⟩, ⟨24, true, (380199/1000000)⟩, ⟨689, true, (4379/20000)⟩, ⟨146, true, (193651/1000000)⟩, ⟨157, true, (121501/1000000)⟩, ⟨268, true, (74401/500000)⟩, ⟨789, true, (11523/62500)⟩, ⟨169, true, (339949/1000000)⟩, ⟨378, true, (337249/1000000)⟩, ⟨239, true, (216501/500000)⟩, ⟨18, true, (414879/1000000)⟩, ⟨149, false, (339164243651/605000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 26, 27, 28, 31, 34, 35, 38, 40, 45, 46, 47, 48, 60, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [31, 5, 0, 37, 36, 33, 22], ⟨678, true, (56947/500000)⟩⟩]
def state112 : List Endpoint := [⟨678, true, (56947/500000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-559367/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-151157/200000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-742563/1000000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-414879/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-216501/500000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-37091/50000),[])]
def factor6 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-107079/200000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-70629/100000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-341/800),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-55379/125000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((605429/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-49457/125000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-354533/1000000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((816247/1000000),[]), (1,[3, 8])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-7069/20000),[])]
def factor16 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-11523/62500),[])]
def factor17 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-193651/1000000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-430613/1000000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-74401/500000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-41519/200000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-380199/1000000),[])]
def factor37 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-101023/250000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-218827/500000),[])]
def factor44 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-5163/40000),[])]
def factor46 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-26307/200000),[])]
def factor47 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-339949/1000000),[])]
def factor48 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-337249/1000000),[])]
def factor49 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-6733/50000),[])]
def factor51 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-121501/1000000),[])]
def factor52 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor53 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-56947/500000),[])]
def factor54 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor55 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-4379/20000),[])]
def factor56 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor57 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor58 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation59
def factor59 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (559367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((559367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (151157/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((151157/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (742563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((742563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (414879/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((414879/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (216501/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((216501/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (37091/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((37091/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (107079/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((107079/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (70629/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((70629/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (341/800)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((341/800):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (55379/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((55379/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (605429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((605429/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (49457/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((49457/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (354533/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((354533/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (183753/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((183753/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (7069/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((7069/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (11523/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((11523/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (193651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((193651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (430613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((430613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (74401/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((74401/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (41519/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((41519/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (380199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((380199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (101023/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((101023/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (218827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((218827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (5163/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((5163/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (26307/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((26307/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (339949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((339949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (337249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((337249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (6733/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((6733/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (121501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((121501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (56947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((56947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (4379/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((4379/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor58
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation59.terms (by simpa [CoordinateRelation59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation59.terms) hs (by decide +kernel) hr
    unfold factor59
    norm_num [CoordinateRelation59.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((156443/500000),(63373/200000)), ((57499/250000),(145067/500000)), ((627813/1000000),(172589/250000)), ((461101/1000000),(544891/1000000)), ((627813/1000000),(172589/250000)), ((130169/200000),(17931/25000)), ((585593/1000000),(347833/500000)), ((141197/500000),(45241/125000)), ((77329/200000),(109061/250000)), ((320327/500000),(2283/3125)), ((124583/125000),1), ((35341/200000),(18211/100000)), ((407171/1000000),(423999/1000000)), ((249427/250000),1)]

def box0 : Box := [((31/251),(43907/100000)), ((31/251),(443493/1000000)), ((556507/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((33649/62500),(220/251)), ((354457/1000000),(220/251)), ((1571/8000),(133801/200000)), ((191859/1000000),(712131/1000000)), ((21103/40000),(220/251)), ((849397/1000000),1), ((31/251),(407917/1000000)), ((31/251),(31657/55000)), ((216517/250000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(54031/100000)⟩, ⟨1,10,true,(849397/1000000)⟩, ⟨1,11,false,(407917/1000000)⟩, ⟨2,0,false,(43907/100000)⟩, ⟨2,13,true,(216517/250000)⟩, ⟨3,5,true,(33649/62500)⟩, ⟨4,1,false,(443493/1000000)⟩, ⟨4,2,true,(556507/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(43907/100000)), ((31/251),(87741/250000)), ((556507/1000000),(855603/1000000)), ((23343/55000),(646927/1000000)), ((218429/500000),(220/251)), ((553357/1000000),(20071/25000)), ((354457/1000000),(220/251)), ((1571/8000),(133801/200000)), ((191859/1000000),(712131/1000000)), ((21103/40000),(220/251)), ((34613/40000),1), ((31/251),(407917/1000000)), ((31/251),(65567/125000)), ((216517/250000),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(87741/250000)⟩, ⟨5,10,true,(34613/40000)⟩, ⟨6,5,true,(553357/1000000)⟩, ⟨7,12,false,(65567/125000)⟩, ⟨8,4,true,(218429/500000)⟩, ⟨9,2,false,(855603/1000000)⟩, ⟨10,3,false,(646927/1000000)⟩, ⟨11,5,false,(20071/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(43907/100000)), ((31/251),(87741/250000)), ((556507/1000000),(855603/1000000)), ((23343/55000),(646927/1000000)), ((218429/500000),(220/251)), ((553357/1000000),(20071/25000)), ((354457/1000000),(207001/250000)), ((1571/8000),(22157/40000)), ((191859/1000000),(296261/500000)), ((569957/1000000),(220/251)), ((34613/40000),1), ((31/251),(407917/1000000)), ((31/251),(65567/125000)), ((881379/1000000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(881379/1000000)⟩, ⟨12,6,false,(207001/250000)⟩, ⟨13,7,false,(147089/250000)⟩, ⟨14,8,false,(26797/40000)⟩, ⟨15,8,false,(639607/1000000)⟩, ⟨16,8,false,(296261/500000)⟩, ⟨17,7,false,(22157/40000)⟩, ⟨18,9,true,(569957/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(43907/100000)), ((31/251),(87741/250000)), ((556507/1000000),(855603/1000000)), ((23343/55000),(646927/1000000)), ((218429/500000),(855603/1000000)), ((553357/1000000),(20071/25000)), ((252197/500000),(412421/500000)), ((2793/12500),(127661/250000)), ((66933/250000),(57391/100000)), ((569957/1000000),(220/251)), ((34613/40000),1), ((31/251),(407917/1000000)), ((31/251),(65567/125000)), ((881379/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,true,(66933/250000)⟩, ⟨20,7,true,(43301/200000)⟩, ⟨21,6,true,(252197/500000)⟩, ⟨22,7,true,(2793/12500)⟩, ⟨23,6,false,(412421/500000)⟩, ⟨24,8,false,(57391/100000)⟩, ⟨25,7,false,(127661/250000)⟩, ⟨26,4,false,(855603/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15879/125000),(43907/100000)), ((137613/1000000),(87741/250000)), ((556507/1000000),(410559/500000)), ((1348/3125),(646927/1000000)), ((218429/500000),(410559/500000)), ((553357/1000000),(20071/25000)), ((252197/500000),(412421/500000)), ((2793/12500),(127661/250000)), ((66933/250000),(27291/50000)), ((569957/1000000),(220/251)), ((34613/40000),1), ((15879/125000),(407917/1000000)), ((137613/1000000),(65567/125000)), ((881379/1000000),1)]
def cutGroup4 : List Cut := [⟨27,0,true,(15879/125000)⟩, ⟨28,11,true,(15879/125000)⟩, ⟨29,2,false,(410559/500000)⟩, ⟨30,4,false,(410559/500000)⟩, ⟨31,12,true,(137613/1000000)⟩, ⟨32,1,true,(137613/1000000)⟩, ⟨33,3,true,(1348/3125)⟩, ⟨34,8,false,(27291/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((117983/500000),(43907/100000)), ((164057/1000000),(87741/250000)), ((142531/250000),(410559/500000)), ((1348/3125),(646927/1000000)), ((94393/200000),(410559/500000)), ((553357/1000000),(20071/25000)), ((252197/500000),(412421/500000)), ((2793/12500),(127661/250000)), ((66933/250000),(27291/50000)), ((569957/1000000),(220/251)), ((87213/100000),1), ((15879/125000),(63361/250000)), ((137613/1000000),(65567/125000)), ((881379/1000000),1)]
def cutGroup5 : List Cut := [⟨35,0,true,(136063/1000000)⟩, ⟨36,0,true,(117983/500000)⟩, ⟨37,4,true,(94393/200000)⟩, ⟨38,1,true,(164057/1000000)⟩, ⟨0,2,true,(142531/250000)⟩, ⟨39,11,false,(367927/1000000)⟩, ⟨1,10,true,(87213/100000)⟩, ⟨1,11,false,(63361/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(87741/250000)), ((597059/1000000),(410559/500000)), ((1348/3125),(646927/1000000)), ((94393/200000),(410559/500000)), ((130169/200000),(20071/25000)), ((252197/500000),(412421/500000)), ((2793/12500),(127661/250000)), ((66933/250000),(27291/50000)), ((569957/1000000),(220/251)), ((89711/100000),1), ((141539/1000000),(63361/250000)), ((164057/1000000),(65567/125000)), ((921389/1000000),1)]
def cutGroup6 : List Cut := [⟨2,0,false,(401301/1000000)⟩, ⟨2,10,true,(89711/100000)⟩, ⟨2,13,true,(921389/1000000)⟩, ⟨3,0,false,(387961/1000000)⟩, ⟨3,5,true,(130169/200000)⟩, ⟨40,12,true,(164057/1000000)⟩, ⟨41,11,true,(141539/1000000)⟩, ⟨4,2,true,(597059/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(145067/500000)), ((597059/1000000),(172589/250000)), ((1348/3125),(585059/1000000)), ((94393/200000),(410559/500000)), ((130169/200000),(20071/25000)), ((252197/500000),(412421/500000)), ((2793/12500),(127661/250000)), ((66933/250000),(27291/50000)), ((569957/1000000),(220/251)), ((930349/1000000),1), ((141539/1000000),(63361/250000)), ((164057/1000000),(3511/8000)), ((921389/1000000),1)]
def cutGroup7 : List Cut := [⟨5,1,false,(145067/500000)⟩, ⟨5,10,true,(905877/1000000)⟩, ⟨7,12,false,(3717/8000)⟩, ⟨42,2,false,(815983/1000000)⟩, ⟨9,2,false,(172589/250000)⟩, ⟨9,10,true,(930349/1000000)⟩, ⟨9,12,false,(3511/8000)⟩, ⟨10,3,false,(585059/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(145067/500000)), ((597059/1000000),(172589/250000)), ((1348/3125),(544891/1000000)), ((113689/200000),(410559/500000)), ((130169/200000),(739641/1000000)), ((252197/500000),(769433/1000000)), ((33519/125000),(127661/250000)), ((66933/250000),(27291/50000)), ((569957/1000000),(220/251)), ((930349/1000000),1), ((141539/1000000),(63361/250000)), ((37761/125000),(3511/8000)), ((475087/500000),1)]
def cutGroup8 : List Cut := [⟨43,12,true,(37761/125000)⟩, ⟨11,3,false,(544891/1000000)⟩, ⟨11,5,false,(739641/1000000)⟩, ⟨11,13,true,(475087/500000)⟩, ⟨44,4,true,(113689/200000)⟩, ⟨45,7,true,(981/4000)⟩, ⟨46,7,true,(33519/125000)⟩, ⟨12,6,false,(769433/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(145067/500000)), ((597059/1000000),(172589/250000)), ((1348/3125),(544891/1000000)), ((113689/200000),(410559/500000)), ((130169/200000),(739641/1000000)), ((269629/500000),(153843/200000)), ((33519/125000),(48839/100000)), ((166049/500000),(496113/1000000)), ((314913/500000),(155179/200000)), ((930349/1000000),1), ((141539/1000000),(63361/250000)), ((37761/125000),(3511/8000)), ((475087/500000),1)]
def cutGroup9 : List Cut := [⟨47,7,false,(48839/100000)⟩, ⟨48,9,true,(314913/500000)⟩, ⟨49,9,false,(41041/50000)⟩, ⟨50,8,true,(166049/500000)⟩, ⟨51,9,false,(155179/200000)⟩, ⟨52,6,true,(269629/500000)⟩, ⟨53,6,false,(153843/200000)⟩, ⟨54,8,false,(496113/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(145067/500000)), ((597059/1000000),(172589/250000)), ((1348/3125),(544891/1000000)), ((113689/200000),(192673/250000)), ((130169/200000),(739641/1000000)), ((269629/500000),(347833/500000)), ((33519/125000),(44097/100000)), ((77329/200000),(470147/1000000)), ((320327/500000),(2283/3125)), ((930349/1000000),1), ((141539/1000000),(63361/250000)), ((37761/125000),(3511/8000)), ((475087/500000),1)]
def cutGroup10 : List Cut := [⟨55,6,false,(347833/500000)⟩, ⟨55,7,false,(238123/500000)⟩, ⟨16,8,false,(470147/1000000)⟩, ⟨17,7,false,(44097/100000)⟩, ⟨18,9,true,(320327/500000)⟩, ⟨19,4,false,(192673/250000)⟩, ⟨19,8,true,(77329/200000)⟩, ⟨19,9,false,(2283/3125)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((117983/500000),(387961/1000000)), ((164057/1000000),(145067/500000)), ((597059/1000000),(172589/250000)), ((1348/3125),(544891/1000000)), ((113689/200000),(172589/250000)), ((130169/200000),(739641/1000000)), ((585593/1000000),(347833/500000)), ((141197/500000),(45241/125000)), ((77329/200000),(109061/250000)), ((320327/500000),(2283/3125)), ((930349/1000000),1), ((35341/200000),(63361/250000)), ((22591/62500),(3511/8000)), ((475087/500000),1)]
def cutGroup11 : List Cut := [⟨56,7,true,(141197/500000)⟩, ⟨21,6,true,(581961/1000000)⟩, ⟨24,8,false,(109061/250000)⟩, ⟨24,12,true,(22591/62500)⟩, ⟨57,6,true,(585593/1000000)⟩, ⟨25,7,false,(45241/125000)⟩, ⟨26,4,false,(172589/250000)⟩, ⟨28,11,true,(35341/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((156443/500000),(387961/1000000)), ((111317/500000),(145067/500000)), ((627813/1000000),(172589/250000)), ((461101/1000000),(544891/1000000)), ((627813/1000000),(172589/250000)), ((130169/200000),(17931/25000)), ((585593/1000000),(347833/500000)), ((141197/500000),(45241/125000)), ((77329/200000),(109061/250000)), ((320327/500000),(2283/3125)), ((930349/1000000),1), ((35341/200000),(63361/250000)), ((22591/62500),(423999/1000000)), ((475087/500000),1)]
def cutGroup12 : List Cut := [⟨58,4,true,(627813/1000000)⟩, ⟨58,5,false,(17931/25000)⟩, ⟨58,12,false,(423999/1000000)⟩, ⟨32,1,true,(193237/1000000)⟩, ⟨33,3,true,(461101/1000000)⟩, ⟨59,2,true,(627813/1000000)⟩, ⟨36,0,true,(156443/500000)⟩, ⟨37,1,true,(111317/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨38,1,true,(57499/250000)⟩, ⟨1,10,true,(963117/1000000)⟩, ⟨1,11,false,(42683/200000)⟩, ⟨2,0,false,(63373/200000)⟩, ⟨2,10,true,(124583/125000)⟩, ⟨2,11,false,(18211/100000)⟩, ⟨2,12,true,(407171/1000000)⟩, ⟨2,13,true,(249427/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor3.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor3 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  exact coordinate_false p hbox hs hstate112


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmmmpmp
