module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsR

/-! The scalar contradiction of the HA/RE route Rmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppp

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((253826001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (3,5,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((39280574551353/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (4,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10658156073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (6,9,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩]) ht3 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: tb11
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (5,0,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (9,2,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    have hp : InTriangle (W 6) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,7) false
    exact h
  let tb18 := (Bracket.fact (0,4,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,7,9) true) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,9⟩) ht18
      (by decide : Plucker.infer ⟨0,2,4,7,9⟩ tb18 = some (Bracket.fact (0,7,9) true))
  let tb19 := (Bracket.fact (0,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨134, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨17, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,1,7) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(1,[245, 127]), (-1,[124, 257]), (-1,[247, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (1,[456, 12]), (-1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 2 1 0 5 6 7
def clause : Clause := [[(-1,[56, 127]), (1,[567, 12]), (-1,[67, 125]), (-1,[57, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(-1,[124, 56]), (1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (1,[167, 25]), (-1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(1,[45, 16]), (-1,[14, 56]), (-1,[46, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(-1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (1,[136, 25]), (-1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by simpa [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C11.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C11.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C12.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [46, 25, 44, 28, 10], ⟨123, true, (100829/1000000)⟩⟩, ⟨.polynomial 1, [26, 22, 24, 23, 2], ⟨127, true, (101353/1000000)⟩⟩, ⟨.polynomial 2, [27, 32, 22, 39, 26, 34, 9], ⟨146, true, (2593/15625)⟩⟩, ⟨.polynomial 3, [44, 23, 39, 28, 43, 25, 11], ⟨456, true, (110613/500000)⟩⟩, ⟨.polynomial 4, [40, 2, 35, 26, 39, 24, 12], ⟨567, true, (71159/500000)⟩⟩, ⟨.polynomial 5, [45, 41, 1], ⟨45, true, (203613/500000)⟩⟩, ⟨.polynomial 6, [46, 40, 3], ⟨14, true, (21997/62500)⟩⟩, ⟨.polynomial 7, [43, 38, 2], ⟨57, true, (164159/500000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (164159/500000)⟩, ⟨14, true, (21997/62500)⟩, ⟨45, true, (203613/500000)⟩, ⟨567, true, (71159/500000)⟩, ⟨456, true, (110613/500000)⟩, ⟨146, true, (2593/15625)⟩, ⟨127, true, (101353/1000000)⟩, ⟨123, true, (100829/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [52, 10], ⟨27, true, (49501/500000)⟩⟩, ⟨.polynomial 9, [42, 17], ⟨127, true, (80399/500000)⟩⟩, ⟨.polynomial 10, [54], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 11, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 12, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [23, 36, 52, 4, 21, 18], ⟨17, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [24, 37, 53, 5, 7, 39], ⟨147, true, (55331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [25, 38, 54, 6, 4, 37, 31], ⟨157, true, (82973/500000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (82973/500000)⟩, ⟨147, true, (55331/500000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨127, true, (80399/500000)⟩, ⟨27, true, (49501/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [24, 36, 50, 59, 8, 37, 0], ⟨567, true, (159147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,7, true⟩, [25, 37, 51, 60, 50, 7], ⟨167, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [24, 14, 54, 58, 22, 6], ⟨468, false, (58357/100000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [5, 1, 50, 53, 65, 18, 46], ⟨236, true, (23549/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [20, 5, 37, 39, 66, 65, 64], ⟨27, true, (13247/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [21, 6, 38, 40, 1, 45, 41], ⟨267, true, (56443/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 33, 35, 37, 50, 2, 48], ⟨237, true, (9319/100000)⟩⟩, ⟨.polynomial 13, [2, 62, 46], ⟨24, true, (31847/100000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (31847/100000)⟩, ⟨237, true, (9319/100000)⟩, ⟨267, true, (56443/500000)⟩, ⟨27, true, (13247/100000)⟩, ⟨236, true, (23549/250000)⟩, ⟨468, false, (58357/100000)⟩, ⟨167, true, (94371/1000000)⟩, ⟨567, true, (159147/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 14, [60, 55, 7], ⟨57, true, (345147/1000000)⟩⟩, ⟨.polynomial 15, [48, 3, 40], ⟨246, true, (149443/500000)⟩⟩, ⟨.polynomial 16, [51, 62, 46, 20, 0, 15, 35], ⟨146, true, (47793/200000)⟩⟩, ⟨.polynomial 17, [47, 2, 5, 16, 17, 63, 36], ⟨167, true, (113837/1000000)⟩⟩, ⟨.polynomial 3, [22, 48, 64, 53, 68, 50, 36], ⟨456, true, (248741/1000000)⟩⟩, ⟨.polynomial 4, [65, 19, 60, 51, 4, 49, 37], ⟨567, true, (169267/1000000)⟩⟩, ⟨.polynomial 5, [70, 66, 1], ⟨45, true, (434741/1000000)⟩⟩, ⟨.polynomial 18, [0, 34, 19], ⟨48, false, (345377/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, false, (345377/500000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨567, true, (169267/1000000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨167, true, (113837/1000000)⟩, ⟨146, true, (47793/200000)⟩, ⟨246, true, (149443/500000)⟩, ⟨57, true, (345147/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 6, [72, 66, 5], ⟨14, true, (84993/200000)⟩⟩, ⟨.polynomial 7, [69, 64, 3], ⟨57, true, (355267/1000000)⟩⟩, ⟨.polynomial 19, [68, 65, 6], ⟨17, true, (299837/1000000)⟩⟩, ⟨.polynomial 20, [23], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 9, [1, 44], ⟨127, true, (172807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [47, 60, 76, 16, 4, 62], ⟨147, true, (60251/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [44, 9, 74, 78, 5, 27], ⟨16, true, (47441/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [45, 10, 75, 79, 77, 3], ⟨68, true, (104321/1000000)⟩⟩]
def state4 : List Endpoint := [⟨68, true, (104321/1000000)⟩, ⟨16, true, (47441/500000)⟩, ⟨147, true, (60251/500000)⟩, ⟨127, true, (172807/1000000)⟩, ⟨58, true, (99/200)⟩, ⟨17, true, (299837/1000000)⟩, ⟨57, true, (355267/1000000)⟩, ⟨14, true, (84993/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨68, true, (104321/1000000)⟩, ⟨16, true, (47441/500000)⟩, ⟨147, true, (60251/500000)⟩, ⟨127, true, (172807/1000000)⟩, ⟨57, true, (355267/1000000)⟩, ⟨48, false, (345377/500000)⟩, ⟨45, true, (434741/1000000)⟩, ⟨456, true, (248741/1000000)⟩, ⟨167, true, (113837/1000000)⟩, ⟨146, true, (47793/200000)⟩, ⟨246, true, (149443/500000)⟩, ⟨24, true, (31847/100000)⟩, ⟨237, true, (9319/100000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨123, true, (100829/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 6, 8, 9, 11, 12, 13, 14, 16, 17, 26, 27, 28, 29, 39, 40, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 76, 79, 80, 82, 83, 84, 86] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [21, 7, 45, 47, 5, 15], ⟨468, false, (8408/15625)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [14, 9, 44, 2, 52, 18, 13], ⟨236, true, (47113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [20, 4, 33, 35, 53, 13, 52], ⟨27, true, (68329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [21, 5, 34, 36, 1, 13, 37], ⟨267, true, (115013/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 29, 31, 33, 44, 2, 43], ⟨237, true, (93211/1000000)⟩⟩, ⟨.polynomial 13, [2, 51, 42], ⟨24, true, (161329/500000)⟩⟩, ⟨.polynomial 21, [55, 7, 40], ⟨12, true, (140441/500000)⟩⟩, ⟨.polynomial 22, [54, 8, 16], ⟨14, true, (426847/1000000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (426847/1000000)⟩, ⟨12, true, (140441/500000)⟩, ⟨24, true, (161329/500000)⟩, ⟨237, true, (93211/1000000)⟩, ⟨267, true, (115013/1000000)⟩, ⟨27, true, (68329/500000)⟩, ⟨236, true, (47113/500000)⟩, ⟨468, false, (8408/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 15, [45, 4, 37], ⟨246, true, (301013/1000000)⟩⟩, ⟨.polynomial 23, [1, 54, 56, 25, 30], ⟨16, true, (19027/200000)⟩⟩, ⟨.polynomial 0, [61, 48, 3, 50, 34], ⟨123, true, (101083/1000000)⟩⟩, ⟨.polynomial 16, [49, 56, 45, 17, 2, 27, 34], ⟨146, true, (121767/500000)⟩⟩, ⟨.polynomial 17, [46, 16, 8, 28, 15, 57, 35], ⟨167, true, (1471/12500)⟩⟩, ⟨.polynomial 3, [19, 47, 58, 51, 60, 49, 35], ⟨456, true, (50929/200000)⟩⟩, ⟨.polynomial 4, [59, 17, 57, 50, 18, 48, 36], ⟨567, true, (2719/15625)⟩⟩, ⟨.polynomial 24, [64, 5, 49], ⟨12, true, (56227/200000)⟩⟩]
def state6 : List Endpoint := [⟨12, true, (56227/200000)⟩, ⟨567, true, (2719/15625)⟩, ⟨456, true, (50929/200000)⟩, ⟨167, true, (1471/12500)⟩, ⟨146, true, (121767/500000)⟩, ⟨123, true, (101083/1000000)⟩, ⟨16, true, (19027/200000)⟩, ⟨246, true, (301013/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [63, 61, 2], ⟨45, true, (88129/200000)⟩⟩, ⟨.polynomial 18, [0, 36, 32], ⟨48, false, (13697/20000)⟩⟩, ⟨.polynomial 6, [65, 8, 6], ⟨14, true, (431669/1000000)⟩⟩, ⟨.polynomial 7, [64, 62, 4], ⟨57, true, (22501/62500)⟩⟩, ⟨.polynomial 19, [10, 63, 7], ⟨17, true, (61163/200000)⟩⟩, ⟨.polynomial 9, [0, 43], ⟨127, true, (44063/250000)⟩⟩, ⟨.polynomial 10, [6], ⟨15, true, (56227/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [47, 60, 69, 20, 4, 61], ⟨147, true, (60703/500000)⟩⟩]
def state7 : List Endpoint := [⟨147, true, (60703/500000)⟩, ⟨15, true, (56227/200000)⟩, ⟨127, true, (44063/250000)⟩, ⟨17, true, (61163/200000)⟩, ⟨57, true, (22501/62500)⟩, ⟨14, true, (431669/1000000)⟩, ⟨48, false, (13697/20000)⟩, ⟨45, true, (88129/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [45, 10, 69, 71, 5, 1], ⟨16, true, (96073/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [46, 11, 70, 72, 7, 40], ⟨468, false, (2669/5000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [39, 13, 69, 1, 77, 15, 21], ⟨236, true, (23567/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 3, 58, 60, 78, 21, 11], ⟨27, true, (137329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [46, 4, 59, 61, 1, 19, 62], ⟨267, true, (57623/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 54, 56, 58, 69, 2, 68], ⟨237, true, (4661/50000)⟩⟩, ⟨.polynomial 13, [2, 76, 67], ⟨24, true, (323329/1000000)⟩⟩, ⟨.polynomial 21, [80, 6, 65], ⟨12, true, (282073/1000000)⟩⟩]
def state8 : List Endpoint := [⟨12, true, (282073/1000000)⟩, ⟨24, true, (323329/1000000)⟩, ⟨237, true, (4661/50000)⟩, ⟨267, true, (57623/500000)⟩, ⟨27, true, (137329/1000000)⟩, ⟨236, true, (23567/250000)⟩, ⟨468, false, (2669/5000)⟩, ⟨16, true, (96073/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨12, true, (282073/1000000)⟩, ⟨24, true, (323329/1000000)⟩, ⟨237, true, (4661/50000)⟩, ⟨267, true, (57623/500000)⟩, ⟨27, true, (137329/1000000)⟩, ⟨16, true, (96073/1000000)⟩, ⟨15, true, (56227/200000)⟩, ⟨127, true, (44063/250000)⟩, ⟨57, true, (22501/62500)⟩, ⟨45, true, (88129/200000)⟩, ⟨146, true, (121767/500000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 9, 10, 12, 15, 20, 32, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [44, 5, 10], ⟨14, true, (432607/1000000)⟩⟩, ⟨.polynomial 15, [35, 4, 27], ⟨246, true, (150623/500000)⟩⟩, ⟨.polynomial 23, [1, 44, 46, 8, 20], ⟨16, true, (481/5000)⟩⟩, ⟨.polynomial 0, [50, 38, 3, 40, 24], ⟨123, true, (101243/1000000)⟩⟩, ⟨.polynomial 16, [39, 46, 35, 13, 2, 10, 24], ⟨146, true, (61339/250000)⟩⟩, ⟨.polynomial 17, [36, 13, 8, 11, 12, 47, 25], ⟨167, true, (23847/200000)⟩⟩, ⟨.polynomial 3, [15, 37, 48, 41, 50, 39, 25], ⟨456, true, (31989/125000)⟩⟩, ⟨.polynomial 4, [49, 14, 47, 40, 15, 38, 26], ⟨567, true, (87887/500000)⟩⟩]
def state9 : List Endpoint := [⟨567, true, (87887/500000)⟩, ⟨456, true, (31989/125000)⟩, ⟨167, true, (23847/200000)⟩, ⟨146, true, (61339/250000)⟩, ⟨123, true, (101243/1000000)⟩, ⟨16, true, (481/5000)⟩, ⟨246, true, (150623/500000)⟩, ⟨14, true, (432607/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [17, 39, 35, 54, 14, 6, 25], ⟨256, true, (3643/20000)⟩⟩, ⟨.polynomial 26, [55, 51, 0], ⟨25, true, (7363/20000)⟩⟩, ⟨.polynomial 24, [56, 7, 41], ⟨12, true, (1411/5000)⟩⟩, ⟨.polynomial 5, [55, 53, 4], ⟨45, true, (55239/125000)⟩⟩, ⟨.polynomial 18, [0, 28, 26], ⟨48, false, (683583/1000000)⟩⟩, ⟨.polynomial 6, [57, 10, 8], ⟨14, true, (108639/250000)⟩⟩, ⟨.polynomial 7, [56, 54, 6], ⟨57, true, (180887/500000)⟩⟩, ⟨.polynomial 19, [12, 55, 9], ⟨17, true, (61687/200000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (61687/200000)⟩, ⟨57, true, (180887/500000)⟩, ⟨14, true, (108639/250000)⟩, ⟨48, false, (683583/1000000)⟩, ⟨45, true, (55239/125000)⟩, ⟨12, true, (1411/5000)⟩, ⟨25, true, (7363/20000)⟩, ⟨256, true, (3643/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [0, 35], ⟨127, true, (88881/500000)⟩⟩, ⟨.polynomial 10, [6], ⟨15, true, (1411/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [39, 52, 61, 22, 4, 53], ⟨147, true, (24359/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [37, 12, 61, 63, 20, 9], ⟨26, true, (93199/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [38, 13, 62, 64, 6, 2], ⟨16, true, (48303/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [39, 14, 63, 65, 8, 35], ⟨468, false, (266437/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [34, 16, 62, 1, 69, 18, 24], ⟨236, true, (47147/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 4, 51, 53, 70, 24, 12], ⟨27, true, (137513/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (137513/1000000)⟩, ⟨236, true, (47147/500000)⟩, ⟨468, false, (266437/500000)⟩, ⟨16, true, (48303/500000)⟩, ⟨26, true, (93199/1000000)⟩, ⟨147, true, (24359/200000)⟩, ⟨15, true, (1411/5000)⟩, ⟨127, true, (88881/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [39, 5, 52, 54, 1, 22, 55], ⟨267, true, (4611/40000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 47, 49, 51, 62, 2, 61], ⟨237, true, (3729/40000)⟩⟩, ⟨.polynomial 13, [2, 69, 60], ⟨24, true, (323513/1000000)⟩⟩, ⟨.polynomial 27, [7, 69, 18], ⟨25, true, (368349/1000000)⟩⟩, ⟨.polynomial 21, [8, 7, 59], ⟨12, true, (56561/200000)⟩⟩, ⟨.polynomial 22, [73, 8, 24], ⟨14, true, (217481/500000)⟩⟩, ⟨.polynomial 15, [64, 5, 56], ⟨246, true, (12051/40000)⟩⟩, ⟨.polynomial 28, [4, 73, 3, 75, 49], ⟨26, true, (373/4000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (373/4000)⟩, ⟨246, true, (12051/40000)⟩, ⟨14, true, (217481/500000)⟩, ⟨12, true, (56561/200000)⟩, ⟨25, true, (368349/1000000)⟩, ⟨24, true, (323513/1000000)⟩, ⟨237, true, (3729/40000)⟩, ⟨267, true, (4611/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨26, true, (373/4000)⟩, ⟨246, true, (12051/40000)⟩, ⟨14, true, (217481/500000)⟩, ⟨12, true, (56561/200000)⟩, ⟨24, true, (323513/1000000)⟩, ⟨237, true, (3729/40000)⟩, ⟨267, true, (4611/40000)⟩, ⟨27, true, (137513/1000000)⟩, ⟨15, true, (1411/5000)⟩, ⟨127, true, (88881/500000)⟩, ⟨57, true, (180887/500000)⟩, ⟨45, true, (55239/125000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 14, 15, 17, 20, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [2, 43, 45, 8, 19], ⟨16, true, (4833/50000)⟩⟩, ⟨.polynomial 0, [48, 37, 4, 39, 23], ⟨123, true, (50671/500000)⟩⟩, ⟨.polynomial 16, [38, 45, 34, 13, 3, 10, 23], ⟨146, true, (61501/250000)⟩⟩, ⟨.polynomial 17, [35, 13, 9, 11, 12, 46, 24], ⟨167, true, (23973/200000)⟩⟩, ⟨.polynomial 3, [15, 36, 47, 40, 49, 38, 24], ⟨456, true, (32023/125000)⟩⟩, ⟨.polynomial 4, [48, 14, 46, 39, 15, 37, 25], ⟨567, true, (7059/40000)⟩⟩, ⟨.polynomial 25, [17, 38, 34, 6, 14, 7, 24], ⟨256, true, (2856/15625)⟩⟩, ⟨.polynomial 26, [7, 50, 0], ⟨25, true, (184517/500000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (184517/500000)⟩, ⟨256, true, (2856/15625)⟩, ⟨567, true, (7059/40000)⟩, ⟨456, true, (32023/125000)⟩, ⟨167, true, (23973/200000)⟩, ⟨146, true, (61501/250000)⟩, ⟨123, true, (50671/500000)⟩, ⟨16, true, (4833/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [8, 7, 40], ⟨12, true, (28291/100000)⟩⟩, ⟨.polynomial 5, [54, 52, 4], ⟨45, true, (55273/125000)⟩⟩, ⟨.polynomial 18, [0, 27, 25], ⟨48, false, (683311/1000000)⟩⟩, ⟨.polynomial 6, [56, 10, 8], ⟨14, true, (27229/62500)⟩⟩, ⟨.polynomial 7, [55, 53, 6], ⟨57, true, (14499/40000)⟩⟩, ⟨.polynomial 19, [12, 54, 9], ⟨17, true, (12381/40000)⟩⟩, ⟨.polynomial 9, [0, 34], ⟨127, true, (178391/1000000)⟩⟩, ⟨.polynomial 10, [6], ⟨15, true, (28291/100000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (28291/100000)⟩, ⟨127, true, (178391/1000000)⟩, ⟨17, true, (12381/40000)⟩, ⟨57, true, (14499/40000)⟩, ⟨14, true, (27229/62500)⟩, ⟨48, false, (683311/1000000)⟩, ⟨45, true, (55273/125000)⟩, ⟨12, true, (28291/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [38, 51, 60, 23, 4, 52], ⟨147, true, (24389/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [36, 12, 60, 62, 21, 9], ⟨26, true, (93343/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [37, 13, 61, 63, 6, 2], ⟨16, true, (96851/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [38, 14, 62, 64, 8, 34], ⟨468, false, (21307/40000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [33, 16, 61, 1, 67, 18, 25], ⟨236, true, (9431/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [37, 4, 50, 52, 68, 25, 12], ⟨27, true, (17201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [38, 5, 51, 53, 1, 23, 54], ⟨267, true, (115281/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 46, 48, 50, 61, 2, 60], ⟨237, true, (23307/250000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (23307/250000)⟩, ⟨267, true, (115281/1000000)⟩, ⟨27, true, (17201/125000)⟩, ⟨236, true, (9431/100000)⟩, ⟨468, false, (21307/40000)⟩, ⟨16, true, (96851/1000000)⟩, ⟨26, true, (93343/1000000)⟩, ⟨147, true, (24389/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [2, 68, 59], ⟨24, true, (40451/125000)⟩⟩, ⟨.polynomial 27, [7, 68, 18], ⟨25, true, (369127/1000000)⟩⟩, ⟨.polynomial 21, [8, 7, 58], ⟨12, true, (141597/500000)⟩⟩, ⟨.polynomial 22, [72, 8, 24], ⟨14, true, (87171/200000)⟩⟩, ⟨.polynomial 15, [63, 5, 55], ⟨246, true, (301281/1000000)⟩⟩, ⟨.polynomial 28, [4, 72, 3, 74, 48], ⟨26, true, (11671/125000)⟩⟩, ⟨.polynomial 23, [2, 73, 75, 14, 49], ⟨16, true, (96877/1000000)⟩⟩, ⟨.polynomial 0, [78, 67, 4, 69, 53], ⟨123, true, (50697/500000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (50697/500000)⟩, ⟨16, true, (96877/1000000)⟩, ⟨26, true, (11671/125000)⟩, ⟨246, true, (301281/1000000)⟩, ⟨14, true, (87171/200000)⟩, ⟨12, true, (141597/500000)⟩, ⟨25, true, (369127/1000000)⟩, ⟨24, true, (40451/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨123, true, (50697/500000)⟩, ⟨16, true, (96877/1000000)⟩, ⟨26, true, (11671/125000)⟩, ⟨246, true, (301281/1000000)⟩, ⟨24, true, (40451/125000)⟩, ⟨237, true, (23307/250000)⟩, ⟨267, true, (115281/1000000)⟩, ⟨27, true, (17201/125000)⟩, ⟨15, true, (28291/100000)⟩, ⟨127, true, (178391/1000000)⟩, ⟨57, true, (14499/40000)⟩, ⟨45, true, (55273/125000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 7, 8, 9, 10, 16, 17, 19, 22, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [36, 43, 32, 11, 3, 8, 21], ⟨146, true, (246353/1000000)⟩⟩, ⟨.polynomial 17, [33, 11, 7, 9, 10, 44, 22], ⟨167, true, (60083/500000)⟩⟩, ⟨.polynomial 3, [13, 34, 45, 38, 47, 36, 22], ⟨456, true, (128121/500000)⟩⟩, ⟨.polynomial 4, [46, 12, 44, 37, 13, 35, 23], ⟨567, true, (176761/1000000)⟩⟩, ⟨.polynomial 25, [15, 36, 32, 6, 12, 7, 22], ⟨256, true, (183123/1000000)⟩⟩, ⟨.polynomial 26, [7, 48, 0], ⟨25, true, (369491/1000000)⟩⟩, ⟨.polynomial 24, [8, 7, 38], ⟨12, true, (56649/200000)⟩⟩, ⟨.polynomial 5, [52, 50, 4], ⟨45, true, (221121/500000)⟩⟩]
def state17 : List Endpoint := [⟨45, true, (221121/500000)⟩, ⟨12, true, (56649/200000)⟩, ⟨25, true, (369491/1000000)⟩, ⟨256, true, (183123/1000000)⟩, ⟨567, true, (176761/1000000)⟩, ⟨456, true, (128121/500000)⟩, ⟨167, true, (60083/500000)⟩, ⟨146, true, (246353/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [0, 25, 23], ⟨48, false, (683253/1000000)⟩⟩, ⟨.polynomial 6, [54, 10, 8], ⟨14, true, (43623/100000)⟩⟩, ⟨.polynomial 7, [53, 51, 6], ⟨57, true, (362761/1000000)⟩⟩, ⟨.polynomial 19, [12, 52, 9], ⟨17, true, (310043/1000000)⟩⟩, ⟨.polynomial 9, [0, 32], ⟨127, true, (178689/1000000)⟩⟩, ⟨.polynomial 10, [6], ⟨15, true, (56649/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [36, 49, 58, 21, 4, 50], ⟨147, true, (122021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [34, 12, 58, 60, 19, 9], ⟨26, true, (93417/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (93417/1000000)⟩, ⟨147, true, (122021/1000000)⟩, ⟨15, true, (56649/200000)⟩, ⟨127, true, (178689/1000000)⟩, ⟨17, true, (310043/1000000)⟩, ⟨57, true, (362761/1000000)⟩, ⟨14, true, (43623/100000)⟩, ⟨48, false, (683253/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [35, 13, 59, 61, 6, 2], ⟨16, true, (24243/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [36, 14, 60, 62, 8, 32], ⟨468, false, (532633/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [31, 16, 59, 1, 65, 18, 23], ⟨236, true, (94319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [35, 4, 48, 50, 66, 23, 12], ⟨27, true, (68827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [36, 5, 49, 51, 1, 23, 52], ⟨267, true, (115283/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 44, 46, 48, 59, 2, 58], ⟨237, true, (9323/100000)⟩⟩, ⟨.polynomial 13, [2, 66, 57], ⟨24, true, (161827/500000)⟩⟩, ⟨.polynomial 27, [7, 66, 18], ⟨25, true, (18477/50000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (18477/50000)⟩, ⟨24, true, (161827/500000)⟩, ⟨237, true, (9323/100000)⟩, ⟨267, true, (115283/1000000)⟩, ⟨27, true, (68827/500000)⟩, ⟨236, true, (94319/1000000)⟩, ⟨468, false, (532633/1000000)⟩, ⟨16, true, (24243/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [8, 7, 56], ⟨12, true, (283389/1000000)⟩⟩, ⟨.polynomial 22, [70, 8, 24], ⟨14, true, (17453/40000)⟩⟩, ⟨.polynomial 15, [61, 5, 53], ⟨246, true, (301283/1000000)⟩⟩, ⟨.polynomial 28, [4, 70, 3, 72, 46], ⟨26, true, (9343/100000)⟩⟩, ⟨.polynomial 23, [2, 71, 73, 14, 47], ⟨16, true, (19397/200000)⟩⟩, ⟨.polynomial 0, [76, 65, 4, 67, 51], ⟨123, true, (101421/1000000)⟩⟩, ⟨.polynomial 16, [66, 73, 62, 22, 3, 16, 51], ⟨146, true, (61627/250000)⟩⟩, ⟨.polynomial 17, [63, 20, 10, 17, 18, 74, 52], ⟨167, true, (120301/1000000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (120301/1000000)⟩, ⟨146, true, (61627/250000)⟩, ⟨123, true, (101421/1000000)⟩, ⟨16, true, (19397/200000)⟩, ⟨26, true, (9343/100000)⟩, ⟨246, true, (301283/1000000)⟩, ⟨14, true, (17453/40000)⟩, ⟨12, true, (283389/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [24, 64, 75, 68, 77, 66, 52], ⟨456, true, (51251/200000)⟩⟩, ⟨.polynomial 4, [76, 20, 74, 67, 22, 65, 53], ⟨567, true, (88443/500000)⟩⟩, ⟨.polynomial 25, [26, 66, 62, 6, 20, 7, 52], ⟨256, true, (7331/40000)⟩⟩, ⟨.polynomial 26, [7, 78, 0], ⟨25, true, (73941/200000)⟩⟩, ⟨.polynomial 24, [8, 7, 68], ⟨12, true, (56683/200000)⟩⟩, ⟨.polynomial 5, [82, 80, 4], ⟨45, true, (88451/200000)⟩⟩, ⟨.polynomial 18, [0, 55, 53], ⟨48, false, (17081/25000)⟩⟩, ⟨.polynomial 6, [84, 10, 8], ⟨14, true, (436493/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (436493/1000000)⟩, ⟨48, false, (17081/25000)⟩, ⟨45, true, (88451/200000)⟩, ⟨12, true, (56683/200000)⟩, ⟨25, true, (73941/200000)⟩, ⟨256, true, (7331/40000)⟩, ⟨567, true, (88443/500000)⟩, ⟨456, true, (51251/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (436493/1000000)⟩, ⟨48, false, (17081/25000)⟩, ⟨45, true, (88451/200000)⟩, ⟨12, true, (56683/200000)⟩, ⟨25, true, (73941/200000)⟩, ⟨256, true, (7331/40000)⟩, ⟨567, true, (88443/500000)⟩, ⟨456, true, (51251/200000)⟩, ⟨167, true, (120301/1000000)⟩, ⟨146, true, (61627/250000)⟩, ⟨123, true, (101421/1000000)⟩, ⟨16, true, (19397/200000)⟩, ⟨246, true, (301283/1000000)⟩, ⟨24, true, (161827/500000)⟩, ⟨237, true, (9323/100000)⟩, ⟨27, true, (68827/500000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 20, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 7, [46, 44, 6], ⟨57, true, (181443/500000)⟩⟩, ⟨.polynomial 19, [12, 45, 9], ⟨17, true, (155143/500000)⟩⟩, ⟨.polynomial 9, [0, 25], ⟨127, true, (178829/1000000)⟩⟩, ⟨.polynomial 10, [6], ⟨15, true, (56683/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [29, 42, 51, 19, 4, 43], ⟨147, true, (15257/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [27, 12, 51, 53, 18, 9], ⟨26, true, (23363/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [28, 13, 52, 54, 6, 2], ⟨16, true, (97031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [29, 14, 53, 55, 8, 26], ⟨468, false, (33289/62500)⟩⟩]
def state22 : List Endpoint := [⟨468, false, (33289/62500)⟩, ⟨16, true, (97031/1000000)⟩, ⟨26, true, (23363/250000)⟩, ⟨147, true, (15257/125000)⟩, ⟨15, true, (56683/200000)⟩, ⟨127, true, (178829/1000000)⟩, ⟨17, true, (155143/500000)⟩, ⟨57, true, (181443/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [25, 16, 52, 1, 58, 18, 22], ⟨236, true, (94323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [29, 4, 41, 43, 59, 22, 12], ⟨27, true, (137677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [30, 5, 42, 44, 1, 22, 45], ⟨267, true, (28821/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 37, 39, 41, 52, 2, 51], ⟨237, true, (93231/1000000)⟩⟩, ⟨.polynomial 13, [2, 59, 50], ⟨24, true, (323677/1000000)⟩⟩, ⟨.polynomial 27, [7, 59, 18], ⟨25, true, (369727/1000000)⟩⟩, ⟨.polynomial 22, [62, 7, 23], ⟨14, true, (436539/1000000)⟩⟩, ⟨.polynomial 15, [53, 4, 45], ⟨246, true, (75321/250000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (75321/250000)⟩, ⟨14, true, (436539/1000000)⟩, ⟨25, true, (369727/1000000)⟩, ⟨24, true, (323677/1000000)⟩, ⟨237, true, (93231/1000000)⟩, ⟨267, true, (28821/250000)⟩, ⟨27, true, (137677/1000000)⟩, ⟨236, true, (94323/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [3, 62, 2, 64, 38], ⟨26, true, (46729/500000)⟩⟩, ⟨.polynomial 23, [2, 63, 65, 13, 39], ⟨16, true, (97037/1000000)⟩⟩, ⟨.polynomial 16, [57, 64, 53, 20, 2, 14, 42], ⟨146, true, (30823/125000)⟩⟩, ⟨.polynomial 17, [54, 18, 8, 15, 16, 65, 43], ⟨167, true, (60183/500000)⟩⟩, ⟨.polynomial 3, [22, 55, 66, 59, 68, 57, 43], ⟨456, true, (128129/500000)⟩⟩, ⟨.polynomial 4, [67, 18, 65, 58, 20, 56, 44], ⟨567, true, (176943/1000000)⟩⟩, ⟨.polynomial 25, [24, 57, 53, 5, 18, 6, 43], ⟨256, true, (3667/20000)⟩⟩, ⟨.polynomial 26, [6, 69, 0], ⟨25, true, (23113/62500)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (23113/62500)⟩, ⟨256, true, (3667/20000)⟩, ⟨567, true, (176943/1000000)⟩, ⟨456, true, (128129/500000)⟩, ⟨167, true, (60183/500000)⟩, ⟨146, true, (30823/125000)⟩, ⟨16, true, (97037/1000000)⟩, ⟨26, true, (46729/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [7, 6, 59], ⟨12, true, (56699/200000)⟩⟩, ⟨.polynomial 5, [73, 71, 4], ⟨45, true, (221129/500000)⟩⟩, ⟨.polynomial 6, [74, 8, 7], ⟨14, true, (436621/1000000)⟩⟩, ⟨.polynomial 7, [73, 71, 5], ⟨57, true, (362943/1000000)⟩⟩, ⟨.polynomial 19, [10, 72, 8], ⟨17, true, (310403/1000000)⟩⟩, ⟨.polynomial 9, [0, 52], ⟨127, true, (178897/1000000)⟩⟩, ⟨.polynomial 10, [5], ⟨15, true, (56699/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [56, 69, 78, 21, 4, 70], ⟨147, true, (61037/500000)⟩⟩]
def state25 : List Endpoint := [⟨147, true, (61037/500000)⟩, ⟨15, true, (56699/200000)⟩, ⟨127, true, (178897/1000000)⟩, ⟨17, true, (310403/1000000)⟩, ⟨57, true, (362943/1000000)⟩, ⟨14, true, (436621/1000000)⟩, ⟨45, true, (221129/500000)⟩, ⟨12, true, (56699/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨147, true, (61037/500000)⟩, ⟨15, true, (56699/200000)⟩, ⟨127, true, (178897/1000000)⟩, ⟨57, true, (362943/1000000)⟩, ⟨14, true, (436621/1000000)⟩, ⟨45, true, (221129/500000)⟩, ⟨12, true, (56699/200000)⟩, ⟨25, true, (23113/62500)⟩, ⟨256, true, (3667/20000)⟩, ⟨456, true, (128129/500000)⟩, ⟨146, true, (30823/125000)⟩, ⟨246, true, (75321/250000)⟩, ⟨24, true, (323677/1000000)⟩, ⟨237, true, (93231/1000000)⟩, ⟨267, true, (28821/250000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨17, false, (24337/40000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 16, 19, 20, 21, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [21, 9, 45, 47, 12, 7], ⟨26, true, (93469/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [22, 10, 46, 48, 5, 2], ⟨16, true, (97059/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [21, 2, 33, 35, 51, 14, 8], ⟨27, true, (17211/125000)⟩⟩, ⟨.polynomial 13, [0, 49, 40], ⟨24, true, (40461/125000)⟩⟩, ⟨.polynomial 27, [3, 49, 12], ⟨25, true, (369819/1000000)⟩⟩, ⟨.polynomial 21, [4, 3, 39], ⟨12, true, (35441/125000)⟩⟩, ⟨.polynomial 22, [53, 4, 16], ⟨14, true, (436643/1000000)⟩⟩, ⟨.polynomial 28, [3, 52, 2, 54, 28], ⟨26, true, (2921/31250)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (2921/31250)⟩, ⟨14, true, (436643/1000000)⟩, ⟨12, true, (35441/125000)⟩, ⟨25, true, (369819/1000000)⟩, ⟨24, true, (40461/125000)⟩, ⟨27, true, (17211/125000)⟩, ⟨16, true, (97059/1000000)⟩, ⟨26, true, (93469/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [1, 53, 55, 9, 29], ⟨16, true, (48531/500000)⟩⟩, ⟨.polynomial 0, [58, 47, 3, 49, 33], ⟨123, true, (101439/1000000)⟩⟩, ⟨.polynomial 16, [48, 55, 44, 15, 21, 11, 33], ⟨146, true, (12331/50000)⟩⟩, ⟨.polynomial 17, [45, 14, 25, 12, 13, 56, 34], ⟨167, true, (30099/250000)⟩⟩, ⟨.polynomial 4, [57, 14, 55, 48, 15, 46, 34], ⟨567, true, (17697/100000)⟩⟩, ⟨.polynomial 25, [18, 47, 43, 5, 14, 24, 33], ⟨256, true, (36677/200000)⟩⟩, ⟨.polynomial 26, [6, 59, 0], ⟨25, true, (369857/1000000)⟩⟩, ⟨.polynomial 24, [7, 6, 49], ⟨12, true, (141767/500000)⟩⟩]
def state27 : List Endpoint := [⟨12, true, (141767/500000)⟩, ⟨25, true, (369857/1000000)⟩, ⟨256, true, (36677/200000)⟩, ⟨567, true, (17697/100000)⟩, ⟨167, true, (30099/250000)⟩, ⟨146, true, (12331/50000)⟩, ⟨123, true, (101439/1000000)⟩, ⟨16, true, (48531/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [63, 7, 5], ⟨14, true, (218341/500000)⟩⟩, ⟨.polynomial 7, [62, 60, 4], ⟨57, true, (36297/100000)⟩⟩, ⟨.polynomial 19, [9, 61, 6], ⟨17, true, (155229/500000)⟩⟩, ⟨.polynomial 9, [0, 41], ⟨127, true, (11183/62500)⟩⟩, ⟨.polynomial 10, [4], ⟨15, true, (141767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [45, 58, 67, 18, 4, 59], ⟨147, true, (61041/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [43, 31, 67, 69, 18, 7], ⟨26, true, (93477/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [44, 32, 68, 70, 6, 2], ⟨16, true, (6067/62500)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (6067/62500)⟩, ⟨26, true, (93477/1000000)⟩, ⟨147, true, (61041/500000)⟩, ⟨15, true, (141767/500000)⟩, ⟨127, true, (11183/62500)⟩, ⟨17, true, (155229/500000)⟩, ⟨57, true, (36297/100000)⟩, ⟨14, true, (218341/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [40, 12, 67, 0, 73, 14, 37], ⟨236, true, (47163/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 3, 56, 58, 74, 21, 9], ⟨27, true, (137693/1000000)⟩⟩, ⟨.polynomial 13, [0, 72, 63], ⟨24, true, (323693/1000000)⟩⟩, ⟨.polynomial 27, [4, 72, 13], ⟨25, true, (184931/500000)⟩⟩, ⟨.polynomial 21, [5, 4, 62], ⟨12, true, (283549/1000000)⟩⟩, ⟨.polynomial 22, [76, 5, 18], ⟨14, true, (109173/250000)⟩⟩, ⟨.polynomial 28, [3, 75, 2, 77, 51], ⟨26, true, (93479/1000000)⟩⟩, ⟨.polynomial 23, [1, 76, 78, 10, 52], ⟨16, true, (97073/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (97073/1000000)⟩, ⟨26, true, (93479/1000000)⟩, ⟨14, true, (109173/250000)⟩, ⟨12, true, (283549/1000000)⟩, ⟨25, true, (184931/500000)⟩, ⟨24, true, (323693/1000000)⟩, ⟨27, true, (137693/1000000)⟩, ⟨236, true, (47163/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨16, true, (97073/1000000)⟩, ⟨26, true, (93479/1000000)⟩, ⟨12, true, (283549/1000000)⟩, ⟨27, true, (137693/1000000)⟩, ⟨236, true, (47163/500000)⟩, ⟨15, true, (141767/500000)⟩, ⟨127, true, (11183/62500)⟩, ⟨57, true, (36297/100000)⟩, ⟨45, true, (221129/500000)⟩, ⟨456, true, (128129/500000)⟩, ⟨246, true, (75321/250000)⟩, ⟨237, true, (93231/1000000)⟩, ⟨267, true, (28821/250000)⟩, ⟨68, true, (104321/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 6, 7, 11, 12, 14, 37, 41, 43, 45, 46, 47, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 0, [41, 30, 2, 32, 19], ⟨123, true, (50721/500000)⟩⟩, ⟨.polynomial 29, [0, 38, 27, 41, 5, 6, 19], ⟨136, true, (1811/15625)⟩⟩, ⟨.polynomial 16, [32, 39, 28, 10, 12, 7, 20], ⟨146, true, (246637/1000000)⟩⟩, ⟨.polynomial 17, [29, 10, 15, 8, 9, 40, 21], ⟨167, true, (12041/100000)⟩⟩, ⟨.polynomial 4, [41, 10, 39, 32, 11, 30, 21], ⟨567, true, (88491/500000)⟩⟩, ⟨.polynomial 24, [6, 5, 31], ⟨12, true, (8861/31250)⟩⟩, ⟨.polynomial 6, [45, 6, 3], ⟨14, true, (43671/100000)⟩⟩, ⟨.polynomial 7, [44, 42, 2], ⟨57, true, (181491/500000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (181491/500000)⟩, ⟨14, true, (43671/100000)⟩, ⟨12, true, (8861/31250)⟩, ⟨567, true, (88491/500000)⟩, ⟨167, true, (12041/100000)⟩, ⟨146, true, (246637/1000000)⟩, ⟨136, true, (1811/15625)⟩, ⟨123, true, (50721/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [8, 43, 4], ⟨17, true, (310483/1000000)⟩⟩, ⟨.polynomial 10, [3], ⟨15, true, (8861/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [29, 39, 48, 13, 3, 40], ⟨147, true, (61043/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,1, true⟩, [27, 20, 48, 50, 4, 1], ⟨16, true, (48539/500000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (48539/500000)⟩, ⟨147, true, (61043/500000)⟩, ⟨15, true, (8861/31250)⟩, ⟨17, true, (310483/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-8861/31250),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-48539/500000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-1811/15625),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-104321/1000000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93231/1000000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-310483/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor20 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[]), (-1,[11]), (1,[10, 11])]
def factor21 : Polynomial := [(1,[10]), ((-211/250),[])]
def factor22 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
def factor32 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation33
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation34
def factor34 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [((278871/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-61043/500000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-181491/500000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (0,7,4,5) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[9]), (1,[3, 8]), (-1,[0, 8])]
def factor42 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (8861/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((8861/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (48539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((48539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (1811/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((1811/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (104321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((104321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93231/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93231/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (310483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((310483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.radial_depth.1
    have hu := hb (⟨458, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (8,4,5)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (8,4,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,4)) at hl
    rw [← signed_areaVars_index (3,8,4) true hs (by decide) (by decide +kernel)] at hl
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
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
  · have he := hb (⟨45, true, (221129/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((221129/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (61043/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((61043/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (181491/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((181491/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,7,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((231257/1000000),(36403/125000)), ((51979/100000),(134599/250000)), ((66147/100000),(164519/200000)), ((635487/1000000),(23529/31250)), ((635487/1000000),(747281/1000000)), ((418801/500000),(861429/1000000)), ((21723/125000),(183869/1000000)), ((78901/200000),(410641/1000000)), ((164471/250000),(350729/500000)), ((77953/200000),(254309/500000)), ((901497/1000000),1), ((7147/31250),(213801/500000)), ((28577/200000),(90341/250000)), ((903281/1000000),1)]

def box0 : Box := [((31/251),(383859/1000000)), ((376569/1000000),(31657/55000)), ((543181/1000000),(865309/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((616141/1000000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((2332/3125),1), ((186027/1000000),(558181/1000000)), ((31/251),(31657/55000)), ((388167/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(383859/1000000)⟩, ⟨0,1,true,(376569/1000000)⟩, ⟨0,5,true,(616141/1000000)⟩, ⟨1,2,true,(543181/1000000)⟩, ⟨1,11,true,(186027/1000000)⟩, ⟨2,2,false,(865309/1000000)⟩, ⟨2,10,true,(2332/3125)⟩, ⟨3,13,true,(388167/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(383859/1000000)), ((376569/1000000),(31657/55000)), ((543181/1000000),(865309/1000000)), ((89251/200000),(220/251)), ((23343/55000),(220/251)), ((616141/1000000),(220/251)), ((128923/1000000),(519331/1000000)), ((235887/1000000),(15299/25000)), ((206167/500000),(220/251)), ((48457/200000),(184509/250000)), ((2332/3125),1), ((186027/1000000),(558181/1000000)), ((31/251),(31657/55000)), ((388167/500000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(89251/200000)⟩, ⟨5,6,true,(128923/1000000)⟩, ⟨6,6,false,(519331/1000000)⟩, ⟨6,7,false,(15299/25000)⟩, ⟨7,7,true,(235887/1000000)⟩, ⟨8,9,true,(190757/1000000)⟩, ⟨9,8,true,(206167/500000)⟩, ⟨10,9,true,(48457/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(383859/1000000)), ((376569/1000000),(31657/55000)), ((543181/1000000),(865309/1000000)), ((89251/200000),(220/251)), ((23343/55000),(220/251)), ((616141/1000000),(220/251)), ((128923/1000000),(299977/1000000)), ((51623/200000),(103719/200000)), ((240689/500000),(220/251)), ((123403/500000),(722651/1000000)), ((2332/3125),1), ((186027/1000000),(558181/1000000)), ((31/251),(31657/55000)), ((388167/500000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(247081/1000000)⟩, ⟨12,9,true,(123403/500000)⟩, ⟨13,9,false,(732223/1000000)⟩, ⟨14,7,true,(51623/200000)⟩, ⟨15,6,false,(299977/1000000)⟩, ⟨15,7,false,(103719/200000)⟩, ⟨16,8,true,(240689/500000)⟩, ⟨17,9,false,(722651/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((38057/200000),(383859/1000000)), ((376569/1000000),(31657/55000)), ((123769/200000),(865309/1000000)), ((596697/1000000),(220/251)), ((23343/55000),(865309/1000000)), ((616141/1000000),(220/251)), ((128923/1000000),(299977/1000000)), ((51623/200000),(103719/200000)), ((240689/500000),(220/251)), ((123403/500000),(722651/1000000)), ((211/250),1), ((186027/1000000),(558181/1000000)), ((31/251),(31657/55000)), ((211/250),1)]
def cutGroup3 : List Cut := [⟨18,4,false,(865309/1000000)⟩, ⟨19,3,true,(596697/1000000)⟩, ⟨19,10,true,(800987/1000000)⟩, ⟨20,10,true,(83583/100000)⟩, ⟨21,10,true,(211/250)⟩, ⟨22,13,true,(211/250)⟩, ⟨23,0,true,(38057/200000)⟩, ⟨23,2,true,(123769/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((38057/200000),(383859/1000000)), ((376569/1000000),(31657/55000)), ((123769/200000),(864473/1000000)), ((596697/1000000),(864473/1000000)), ((460569/1000000),(864473/1000000)), ((616141/1000000),(874489/1000000)), ((128923/1000000),(299977/1000000)), ((51623/200000),(103719/200000)), ((240689/500000),(220/251)), ((123403/500000),(722651/1000000)), ((211/250),1), ((38057/200000),(558181/1000000)), ((33981/250000),(31657/55000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨24,11,true,(38057/200000)⟩, ⟨25,2,false,(864473/1000000)⟩, ⟨26,4,false,(864473/1000000)⟩, ⟨27,3,false,(874489/1000000)⟩, ⟨28,5,false,(874489/1000000)⟩, ⟨29,12,true,(33981/250000)⟩, ⟨30,4,true,(460569/1000000)⟩, ⟨31,3,false,(864473/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((190611/1000000),(376751/1000000)), ((414623/1000000),(569681/1000000)), ((123769/200000),(864473/1000000)), ((596697/1000000),(864473/1000000)), ((596697/1000000),(864473/1000000)), ((688349/1000000),(874489/1000000)), ((128923/1000000),(299977/1000000)), ((51623/200000),(103719/200000)), ((240689/500000),(432391/500000)), ((123403/500000),(722651/1000000)), ((211/250),1), ((38057/200000),(527903/1000000)), ((33981/250000),(31657/55000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨31,4,true,(596697/1000000)⟩, ⟨32,1,false,(569681/1000000)⟩, ⟨33,8,false,(432391/500000)⟩, ⟨34,11,false,(527903/1000000)⟩, ⟨35,0,true,(190611/1000000)⟩, ⟨0,0,false,(376751/1000000)⟩, ⟨0,1,true,(414623/1000000)⟩, ⟨0,5,true,(688349/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((190611/1000000),(376751/1000000)), ((414623/1000000),(569681/1000000)), ((123769/200000),(42239/50000)), ((596697/1000000),(201471/250000)), ((596697/1000000),(864473/1000000)), ((688349/1000000),(436169/500000)), ((128923/1000000),(299977/1000000)), ((51623/200000),(103719/200000)), ((240689/500000),(432391/500000)), ((123403/500000),(722651/1000000)), ((211/250),1), ((41347/200000),(485591/1000000)), ((135989/1000000),(566063/1000000)), ((422477/500000),1)]
def cutGroup6 : List Cut := [⟨36,3,false,(201471/250000)⟩, ⟨37,12,true,(135989/1000000)⟩, ⟨1,11,true,(41347/200000)⟩, ⟨2,2,false,(42239/50000)⟩, ⟨3,5,false,(436169/500000)⟩, ⟨3,12,false,(566063/1000000)⟩, ⟨3,13,true,(422477/500000)⟩, ⟨4,11,false,(485591/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((190611/1000000),(376751/1000000)), ((414623/1000000),(569681/1000000)), ((123769/200000),(42239/50000)), ((596697/1000000),(201471/250000)), ((596697/1000000),(864473/1000000)), ((688349/1000000),(436169/500000)), ((89/625),(299977/1000000)), ((317683/1000000),(103719/200000)), ((240689/500000),(42239/50000)), ((167629/500000),(129089/200000)), ((211/250),1), ((41347/200000),(485591/1000000)), ((135989/1000000),(566063/1000000)), ((422477/500000),1)]
def cutGroup7 : List Cut := [⟨5,6,true,(89/625)⟩, ⟨7,7,true,(74307/250000)⟩, ⟨38,8,false,(42239/50000)⟩, ⟨39,9,false,(718263/1000000)⟩, ⟨10,9,true,(72843/250000)⟩, ⟨11,7,true,(317683/1000000)⟩, ⟨12,9,true,(167629/500000)⟩, ⟨13,9,false,(129089/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((190611/1000000),(376751/1000000)), ((414623/1000000),(134599/250000)), ((123769/200000),(42239/50000)), ((635487/1000000),(201471/250000)), ((596697/1000000),(42239/50000)), ((688349/1000000),(436169/500000)), ((89/625),(7503/31250)), ((341437/1000000),(122759/250000)), ((71083/125000),(42239/50000)), ((167629/500000),(129089/200000)), ((211/250),1), ((41347/200000),(485591/1000000)), ((135989/1000000),(566063/1000000)), ((422477/500000),1)]
def cutGroup8 : List Cut := [⟨14,7,true,(341437/1000000)⟩, ⟨15,6,false,(7503/31250)⟩, ⟨15,7,false,(122759/250000)⟩, ⟨40,8,true,(10497/20000)⟩, ⟨16,8,true,(71083/125000)⟩, ⟨18,4,false,(42239/50000)⟩, ⟨19,1,false,(134599/250000)⟩, ⟨19,3,true,(635487/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((1081/5000),(376751/1000000)), ((414623/1000000),(134599/250000)), ((66147/100000),(842289/1000000)), ((635487/1000000),(201471/250000)), ((596697/1000000),(842289/1000000)), ((688349/1000000),(108541/125000)), ((89/625),(7503/31250)), ((341437/1000000),(122759/250000)), ((71083/125000),(42239/50000)), ((167629/500000),(129089/200000)), ((901497/1000000),1), ((1081/5000),(485591/1000000)), ((135989/1000000),(566063/1000000)), ((422477/500000),1)]
def cutGroup9 : List Cut := [⟨19,10,true,(876227/1000000)⟩, ⟨20,10,true,(901497/1000000)⟩, ⟨23,0,true,(1081/5000)⟩, ⟨23,2,true,(66147/100000)⟩, ⟨24,11,true,(1081/5000)⟩, ⟨25,2,false,(842289/1000000)⟩, ⟨26,4,false,(842289/1000000)⟩, ⟨28,5,false,(108541/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((217459/1000000),(85417/250000)), ((414623/1000000),(134599/250000)), ((66147/100000),(842289/1000000)), ((635487/1000000),(201471/250000)), ((635487/1000000),(842289/1000000)), ((688349/1000000),(108541/125000)), ((89/625),(7503/31250)), ((341437/1000000),(122759/250000)), ((71083/125000),(350729/500000)), ((167629/500000),(589903/1000000)), ((901497/1000000),1), ((1081/5000),(117737/250000)), ((14261/100000),(543879/1000000)), ((422477/500000),1)]
def cutGroup10 : List Cut := [⟨28,12,false,(543879/1000000)⟩, ⟨29,12,true,(14261/100000)⟩, ⟨31,4,true,(635487/1000000)⟩, ⟨33,8,false,(350729/500000)⟩, ⟨41,9,false,(589903/1000000)⟩, ⟨34,11,false,(117737/250000)⟩, ⟨35,0,true,(217459/1000000)⟩, ⟨0,0,false,(85417/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((217459/1000000),(85417/250000)), ((435651/1000000),(134599/250000)), ((66147/100000),(164519/200000)), ((635487/1000000),(23529/31250)), ((635487/1000000),(40701/50000)), ((744119/1000000),(861429/1000000)), ((89/625),(7503/31250)), ((341437/1000000),(122759/250000)), ((71083/125000),(350729/500000)), ((167629/500000),(589903/1000000)), ((901497/1000000),1), ((7147/31250),(117737/250000)), ((28577/200000),(543879/1000000)), ((422477/500000),1)]
def cutGroup11 : List Cut := [⟨0,1,true,(435651/1000000)⟩, ⟨0,5,true,(744119/1000000)⟩, ⟨36,3,false,(23529/31250)⟩, ⟨36,4,false,(40701/50000)⟩, ⟨37,12,true,(28577/200000)⟩, ⟨1,11,true,(7147/31250)⟩, ⟨2,2,false,(164519/200000)⟩, ⟨3,5,false,(861429/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((231257/1000000),(85417/250000)), ((435651/1000000),(134599/250000)), ((66147/100000),(164519/200000)), ((635487/1000000),(23529/31250)), ((635487/1000000),(40701/50000)), ((744119/1000000),(861429/1000000)), ((150749/1000000),(7503/31250)), ((75071/200000),(122759/250000)), ((71083/125000),(350729/500000)), ((77953/200000),(137839/250000)), ((901497/1000000),1), ((7147/31250),(213801/500000)), ((28577/200000),(45057/100000)), ((903281/1000000),1)]
def cutGroup12 : List Cut := [⟨3,12,false,(45057/100000)⟩, ⟨3,13,true,(903281/1000000)⟩, ⟨4,11,false,(213801/500000)⟩, ⟨5,6,true,(150749/1000000)⟩, ⟨11,7,true,(75071/200000)⟩, ⟨12,9,true,(77953/200000)⟩, ⟨13,9,false,(137839/250000)⟩, ⟨42,0,true,(231257/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((231257/1000000),(36403/125000)), ((51979/100000),(134599/250000)), ((66147/100000),(164519/200000)), ((635487/1000000),(23529/31250)), ((635487/1000000),(40701/50000)), ((418801/500000),(861429/1000000)), ((21723/125000),(183869/1000000)), ((78901/200000),(410641/1000000)), ((71083/125000),(350729/500000)), ((77953/200000),(137839/250000)), ((901497/1000000),1), ((7147/31250),(213801/500000)), ((28577/200000),(45057/100000)), ((903281/1000000),1)]
def cutGroup13 : List Cut := [⟨42,6,true,(21723/125000)⟩, ⟨42,7,false,(444051/1000000)⟩, ⟨14,0,false,(36403/125000)⟩, ⟨14,7,true,(78901/200000)⟩, ⟨15,1,true,(51979/100000)⟩, ⟨15,5,true,(418801/500000)⟩, ⟨15,6,false,(183869/1000000)⟩, ⟨15,7,false,(410641/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨43,12,false,(90341/250000)⟩, ⟨40,8,true,(150119/250000)⟩, ⟨40,9,false,(254309/500000)⟩, ⟨16,4,false,(747281/1000000)⟩, ⟨16,8,true,(164471/250000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor19.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor19 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  exact coordinate_false p hbox hs hstate31


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppp
