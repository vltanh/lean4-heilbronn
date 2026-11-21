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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmm

/-! The scalar contradiction of the CR/FS route Rpmmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23761574033/690250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((491970797517/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((48081213267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((541312141267/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht4 (by rfl)
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: tb12
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(-1,[356, 379]), (1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 2 3 5 6 9
def clause : Clause := [[(-1,[356, 29]), (-1,[569, 23]), (-1,[369, 25]), (1,[359, 26])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 0 5 7 8
def clause : Clause := [[(-1,[57, 368]), (1,[578, 36]), (-1,[78, 356]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (1,[36, 357]), (-1,[37, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,2,3,9⟩
def clause : Clause := [[(-1,[25, 359]), (1,[35, 259]), (-1,[59, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(-1,[359, 679]), (-1,[369, 579]), (1,[379, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 7 2 3 5 9
def clause : Clause := [[(-1,[235, 679]), (1,[359, 267]), (-1,[259, 367]), (-1,[239, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 8 9 3 5 6 7
def clause : Clause := [[(-1,[356, 789]), (1,[567, 389]), (-1,[367, 589]), (-1,[357, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (3,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 7 0 4 5 8
def clause : Clause := [[(-1,[45, 678]), (-1,[458, 67]), (1,[58, 467]), (-1,[48, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (-1,[357, 139]), (1,[359, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(-1,[139, 679]), (-1,[369, 179]), (1,[379, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (-1,[357, 69]), (-1,[57, 369]), (1,[37, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 3 5 1 7
def clause : Clause := [[(-1,[135, 679]), (-1,[157, 369]), (1,[137, 569]), (-1,[357, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.2
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 55, 34], ⟨37, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [12, 56, 51], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [9, 36, 25], ⟨137, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [9, 31, 23], ⟨357, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [10, 38, 24], ⟨379, false, (380989/1000000)⟩⟩, ⟨.polynomial 4, [68, 61, 66, 64, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [69, 42, 0, 54, 19], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [66, 39, 1, 40, 14], ⟨39, true, (19703/125000)⟩⟩]
def state0 : List Endpoint := [⟨39, true, (19703/125000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (380989/1000000)⟩, ⟨357, false, (566989/1000000)⟩, ⟨137, false, (100899/200000)⟩, ⟨578, false, (100899/200000)⟩, ⟨37, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [43, 36, 41, 39, 4], ⟨369, true, (129087/1000000)⟩⟩, ⟨.polynomial 8, [65, 43, 64, 45, 22], ⟨157, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [69, 32, 66, 43, 17], ⟨59, true, (147273/1000000)⟩⟩, ⟨.polynomial 10, [66, 44, 0, 45, 24], ⟨579, true, (24103/200000)⟩⟩, ⟨.polynomial 11, [6, 37, 65, 51, 9], ⟨14, true, (1528/15625)⟩⟩, ⟨.polynomial 12, [7, 35, 65, 49, 18], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 13, [52, 4, 48, 39, 11], ⟨457, true, (4341/40000)⟩⟩, ⟨.polynomial 14, [49, 33, 46, 3, 10], ⟨567, true, (48761/500000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (48761/500000)⟩, ⟨457, true, (4341/40000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (1528/15625)⟩, ⟨579, true, (24103/200000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨157, true, (103239/1000000)⟩, ⟨369, true, (129087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 38, 68, 49, 26], ⟨139, true, (120003/1000000)⟩⟩, ⟨.polynomial 16, [52, 77, 38, 80, 8, 79, 23], ⟨26, true, (46887/500000)⟩⟩, ⟨.polynomial 17, [57, 73, 43, 77, 56, 4, 30], ⟨137, true, (97173/500000)⟩⟩, ⟨.polynomial 18, [48, 8, 35, 78, 46, 74, 30], ⟨379, true, (75059/500000)⟩⟩, ⟨.polynomial 19, [79, 62, 53, 81, 9, 13, 28], ⟨39, true, (172639/1000000)⟩⟩, ⟨.polynomial 20, [76, 51, 71, 56, 75, 52, 19], ⟨36, true, (196509/1000000)⟩⟩, ⟨.polynomial 21, [84, 47, 65, 9, 77, 68, 25], ⟨27, true, (8091/62500)⟩⟩, ⟨.polynomial 22, [82, 48, 9, 61, 17, 8, 30], ⟨47, true, (24219/200000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (24219/200000)⟩, ⟨27, true, (8091/62500)⟩, ⟨36, true, (196509/1000000)⟩, ⟨39, true, (172639/1000000)⟩, ⟨379, true, (75059/500000)⟩, ⟨137, true, (97173/500000)⟩, ⟨26, true, (46887/500000)⟩, ⟨139, true, (120003/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 42, 13, 55, 3, 8, 30], ⟨67, true, (63131/500000)⟩⟩, ⟨.polynomial 24, [84, 44, 59, 76, 80, 55, 24], ⟨568, true, (196509/1000000)⟩⟩, ⟨.polynomial 25, [85, 42, 60, 75, 81, 53, 26], ⟨37, true, (237769/1000000)⟩⟩, ⟨.polynomial 26, [9, 85, 72], ⟨24, true, (139887/500000)⟩⟩, ⟨.polynomial 27, [5, 83, 71], ⟨25, true, (4929/15625)⟩⟩, ⟨.polynomial 28, [5, 84, 14], ⟨45, true, (16131/50000)⟩⟩, ⟨.polynomial 29, [85, 5, 14], ⟨56, true, (19799/62500)⟩⟩, ⟨.polynomial 30, [6, 82, 50], ⟨78, true, (156131/500000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (156131/500000)⟩, ⟨56, true, (19799/62500)⟩, ⟨45, true, (16131/50000)⟩, ⟨25, true, (4929/15625)⟩, ⟨24, true, (139887/500000)⟩, ⟨37, true, (237769/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨67, true, (63131/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨78, true, (156131/500000)⟩, ⟨56, true, (19799/62500)⟩, ⟨45, true, (16131/50000)⟩, ⟨25, true, (4929/15625)⟩, ⟨24, true, (139887/500000)⟩, ⟨37, true, (237769/1000000)⟩, ⟨568, true, (196509/1000000)⟩, ⟨47, true, (24219/200000)⟩, ⟨27, true, (8091/62500)⟩, ⟨36, true, (196509/1000000)⟩, ⟨379, true, (75059/500000)⟩, ⟨137, true, (97173/500000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨567, true, (48761/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨579, true, (24103/200000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 18, 20, 21, 32, 33, 34, 35, 36, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 54, 56, 57, 58, 61, 63, 65, 67, 68, 69, 70, 72, 73, 75, 76, 77, 79, 80, 83, 84, 86, 87, 89, 90, 91, 93, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [23, 40, 18], ⟨139, false, (615901/1000000)⟩⟩, ⟨.polynomial 32, [42, 40, 14], ⟨357, true, (141761/500000)⟩⟩, ⟨.polynomial 33, [24, 12, 17], ⟨357, false, (120589/250000)⟩⟩, ⟨.polynomial 34, [16, 18, 35], ⟨569, true, (311037/1000000)⟩⟩, ⟨.polynomial 35, [62, 26], ⟨39, true, (7327/40000)⟩⟩, ⟨.polynomial 36, [43, 2], ⟨358, true, (18431/125000)⟩⟩, ⟨.polynomial 37, [20], ⟨13, true, (21567/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [35, 54, 62, 15, 36, 31], ⟨247, false, (597/1000)⟩⟩]
def state4 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨358, true, (18431/125000)⟩, ⟨39, true, (7327/40000)⟩, ⟨569, true, (311037/1000000)⟩, ⟨357, false, (120589/250000)⟩, ⟨357, true, (141761/500000)⟩, ⟨139, false, (615901/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 49, 9, 17, 64, 51, 45], ⟨468, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [36, 7, 64, 14, 36], ⟨37, false, (499973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [37, 8, 65, 15, 3, 33], ⟨137, false, (465091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [38, 9, 66, 16, 13, 56], ⟨457, true, (117463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [39, 10, 67, 17, 26, 54], ⟨157, true, (54259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [40, 11, 68, 18, 67, 7], ⟨578, true, (48027/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [41, 12, 69, 19, 30, 54], ⟨579, true, (4851/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 13, 70, 20, 68, 27, 49], ⟨179, true, (19173/200000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (19173/200000)⟩, ⟨579, true, (4851/40000)⟩, ⟨578, true, (48027/200000)⟩, ⟨157, true, (54259/500000)⟩, ⟨457, true, (117463/1000000)⟩, ⟨137, false, (465091/1000000)⟩, ⟨37, false, (499973/1000000)⟩, ⟨468, true, (22547/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 22, 68, 17, 76, 67, 66], ⟨236, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [43, 3, 17, 72, 44, 11], ⟨357, false, (113897/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [44, 4, 18, 73, 44], ⟨578, false, (471233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [11, 54, 65, 68, 69, 62, 57], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 7, 31, 18, 80, 23, 79], ⟨27, true, (5693/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [3, 34, 60, 62, 81, 24, 0], ⟨26, true, (148479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [4, 35, 61, 63, 64, 33], ⟨136, true, (181339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [5, 36, 62, 64, 63, 33], ⟨369, true, (172311/1000000)⟩⟩]
def state6 : List Endpoint := [⟨369, true, (172311/1000000)⟩, ⟨136, true, (181339/1000000)⟩, ⟨26, true, (148479/1000000)⟩, ⟨27, true, (5693/40000)⟩, ⟨368, true, (60987/500000)⟩, ⟨578, false, (471233/1000000)⟩, ⟨357, false, (113897/250000)⟩, ⟨236, true, (22547/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [46, 20, 0, 65, 17, 38, 77], ⟨16, true, (51261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [47, 21, 1, 66, 47], ⟨569, false, (243839/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [48, 11, 36, 24, 48], ⟨379, false, (10881/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [47, 14, 63, 15, 31, 30, 86], ⟨27, true, (164157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 15, 64, 16, 85, 29, 3], ⟨67, true, (131101/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [3, 61, 14, 42, 87, 38, 24], ⟨37, true, (56781/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [4, 62, 15, 43, 72, 7, 42], ⟨137, true, (61179/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [5, 63, 16, 44, 71, 7], ⟨379, true, (35039/200000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (35039/200000)⟩, ⟨137, true, (61179/250000)⟩, ⟨37, true, (56781/200000)⟩, ⟨67, true, (131101/1000000)⟩, ⟨27, true, (164157/1000000)⟩, ⟨379, false, (10881/31250)⟩, ⟨569, false, (243839/500000)⟩, ⟨16, true, (51261/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [10, 89, 81], ⟨24, true, (334479/1000000)⟩⟩, ⟨.polynomial 39, [5, 88, 80], ⟨25, true, (350157/1000000)⟩⟩, ⟨.polynomial 40, [41, 89, 22], ⟨45, true, (165779/500000)⟩⟩, ⟨.polynomial 41, [92, 87, 26], ⟨48, true, (59747/200000)⟩⟩, ⟨.polynomial 42, [7, 88, 69], ⟨78, true, (317101/1000000)⟩⟩, ⟨.polynomial 43, [20, 85, 78], ⟨235, true, (59747/200000)⟩⟩, ⟨.polynomial 44, [77, 18, 71], ⟨378, true, (153987/500000)⟩⟩, ⟨.polynomial 45, [19, 15, 70], ⟨389, true, (77457/200000)⟩⟩]
def state8 : List Endpoint := [⟨389, true, (77457/200000)⟩, ⟨378, true, (153987/500000)⟩, ⟨235, true, (59747/200000)⟩, ⟨78, true, (317101/1000000)⟩, ⟨48, true, (59747/200000)⟩, ⟨45, true, (165779/500000)⟩, ⟨25, true, (350157/1000000)⟩, ⟨24, true, (334479/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨389, true, (77457/200000)⟩, ⟨378, true, (153987/500000)⟩, ⟨235, true, (59747/200000)⟩, ⟨78, true, (317101/1000000)⟩, ⟨48, true, (59747/200000)⟩, ⟨45, true, (165779/500000)⟩, ⟨25, true, (350157/1000000)⟩, ⟨24, true, (334479/1000000)⟩, ⟨379, true, (35039/200000)⟩, ⟨137, true, (61179/250000)⟩, ⟨37, true, (56781/200000)⟩, ⟨379, false, (10881/31250)⟩, ⟨569, false, (243839/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨578, false, (471233/1000000)⟩, ⟨357, false, (113897/250000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (4851/40000)⟩, ⟨578, true, (48027/200000)⟩, ⟨157, true, (54259/500000)⟩, ⟨457, true, (117463/1000000)⟩, ⟨137, false, (465091/1000000)⟩, ⟨37, false, (499973/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨358, true, (18431/125000)⟩, ⟨39, true, (7327/40000)⟩, ⟨357, true, (141761/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 38, 39, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [20, 47, 19], ⟨145, true, (318981/1000000)⟩⟩, ⟨.polynomial 47, [19, 18, 42], ⟨589, true, (45441/100000)⟩⟩, ⟨.polynomial 4, [68, 30, 67, 66, 42], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 48, [69, 53, 28, 5, 42], ⟨239, true, (136067/1000000)⟩⟩, ⟨.polynomial 49, [68, 53, 14, 55, 19], ⟨36, true, (199621/1000000)⟩⟩, ⟨.polynomial 7, [56, 13, 55, 54, 20], ⟨369, true, (17743/100000)⟩⟩, ⟨.polynomial 50, [12, 56, 35, 8, 45], ⟨259, true, (163723/500000)⟩⟩, ⟨.polynomial 9, [71, 52, 35, 57, 43], ⟨59, true, (159019/1000000)⟩⟩]
def state9 : List Endpoint := [⟨59, true, (159019/1000000)⟩, ⟨259, true, (163723/500000)⟩, ⟨369, true, (17743/100000)⟩, ⟨36, true, (199621/1000000)⟩, ⟨239, true, (136067/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨589, true, (45441/100000)⟩, ⟨145, true, (318981/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [70, 58, 0, 34, 47], ⟨579, true, (62537/500000)⟩⟩, ⟨.polynomial 51, [61, 57, 33, 8, 41], ⟨345, true, (132933/1000000)⟩⟩, ⟨.polynomial 12, [7, 55, 70, 62, 37], ⟨15, true, (121111/1000000)⟩⟩, ⟨.polynomial 13, [65, 30, 37, 58, 32], ⟨457, true, (121791/1000000)⟩⟩, ⟨.polynomial 14, [38, 55, 61, 3, 23], ⟨567, true, (109133/1000000)⟩⟩, ⟨.polynomial 15, [38, 58, 73, 63, 50], ⟨139, true, (123603/1000000)⟩⟩, ⟨.polynomial 52, [64, 57, 8, 5, 26], ⟨379, true, (3557/20000)⟩⟩, ⟨.polynomial 53, [1, 56, 15, 31, 26], ⟨189, true, (139641/1000000)⟩⟩]
def state10 : List Endpoint := [⟨189, true, (139641/1000000)⟩, ⟨379, true, (3557/20000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨567, true, (109133/1000000)⟩, ⟨457, true, (121791/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨345, true, (132933/1000000)⟩, ⟨579, true, (62537/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [21, 29, 64, 11, 20, 67, 54], ⟨346, true, (99017/1000000)⟩⟩, ⟨.polynomial 20, [79, 30, 20, 68, 78, 66, 31], ⟨36, true, (223617/1000000)⟩⟩, ⟨.polynomial 55, [7, 3, 63, 28, 78, 44, 39], ⟨59, true, (6391/40000)⟩⟩, ⟨.polynomial 22, [83, 66, 8, 73, 16, 7, 55], ⟨47, true, (31801/250000)⟩⟩, ⟨.polynomial 23, [84, 63, 1, 69, 45, 7, 55], ⟨67, true, (32999/250000)⟩⟩, ⟨.polynomial 56, [23, 64, 14, 70, 17, 8, 56], ⟨267, true, (48529/500000)⟩⟩, ⟨.polynomial 24, [86, 66, 48, 81, 84, 35, 44], ⟨568, true, (204517/1000000)⟩⟩, ⟨.polynomial 57, [74, 64, 72, 21, 49, 65, 57], ⟨567, true, (22399/200000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (22399/200000)⟩, ⟨568, true, (204517/1000000)⟩, ⟨267, true, (48529/500000)⟩, ⟨67, true, (32999/250000)⟩, ⟨47, true, (31801/250000)⟩, ⟨59, true, (6391/40000)⟩, ⟨36, true, (223617/1000000)⟩, ⟨346, true, (99017/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨567, true, (22399/200000)⟩, ⟨568, true, (204517/1000000)⟩, ⟨267, true, (48529/500000)⟩, ⟨67, true, (32999/250000)⟩, ⟨47, true, (31801/250000)⟩, ⟨59, true, (6391/40000)⟩, ⟨36, true, (223617/1000000)⟩, ⟨346, true, (99017/1000000)⟩, ⟨189, true, (139641/1000000)⟩, ⟨379, true, (3557/20000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨457, true, (121791/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨345, true, (132933/1000000)⟩, ⟨579, true, (62537/500000)⟩, ⟨378, true, (153987/500000)⟩, ⟨235, true, (59747/200000)⟩, ⟨48, true, (59747/200000)⟩, ⟨25, true, (350157/1000000)⟩, ⟨24, true, (334479/1000000)⟩, ⟨137, true, (61179/250000)⟩, ⟨37, true, (56781/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 25, 26, 28, 30, 31, 33, 34, 47, 51, 54, 55, 56, 57, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [4, 51, 11], ⟨45, true, (68399/200000)⟩⟩, ⟨.polynomial 29, [52, 4, 1], ⟨56, true, (336991/1000000)⟩⟩, ⟨.polynomial 30, [5, 50, 36], ⟨78, true, (79499/250000)⟩⟩, ⟨.polynomial 58, [10, 42, 39], ⟨347, true, (285017/1000000)⟩⟩, ⟨.polynomial 32, [45, 43, 4], ⟨357, true, (59599/200000)⟩⟩, ⟨.polynomial 33, [33, 14, 19], ⟨357, false, (90013/200000)⟩⟩, ⟨.polynomial 33, [1, 34, 20], ⟨379, false, (1031/3125)⟩⟩, ⟨.polynomial 34, [7, 21, 40], ⟨569, true, (330069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (330069/1000000)⟩, ⟨379, false, (1031/3125)⟩, ⟨357, false, (90013/200000)⟩, ⟨357, true, (59599/200000)⟩, ⟨347, true, (285017/1000000)⟩, ⟨78, true, (79499/250000)⟩, ⟨56, true, (336991/1000000)⟩, ⟨45, true, (68399/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 59, [29, 1], ⟨39, true, (24043/125000)⟩⟩, ⟨.polynomial 36, [24, 3], ⟨358, true, (172481/1000000)⟩⟩, ⟨.polynomial 37, [22], ⟨13, true, (121111/1000000)⟩⟩, ⟨.polynomial 60, [24], ⟨135, false, (867067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [42, 53, 10, 18, 29, 55, 50], ⟨468, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [43, 8, 64, 34, 43], ⟨37, false, (971/2000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [44, 9, 65, 35, 3, 2], ⟨137, false, (219551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [45, 10, 66, 36, 14, 28], ⟨457, true, (65189/500000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (65189/500000)⟩, ⟨137, false, (219551/500000)⟩, ⟨37, false, (971/2000)⟩, ⟨468, true, (114829/1000000)⟩, ⟨135, false, (867067/1000000)⟩, ⟨13, true, (121111/1000000)⟩, ⟨358, true, (172481/1000000)⟩, ⟨39, true, (24043/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [46, 11, 67, 37, 28, 58], ⟨157, true, (28703/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [47, 12, 68, 38, 67, 7], ⟨578, true, (1017/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [48, 13, 69, 39, 23, 58], ⟨579, true, (127957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 20, 67, 17, 74, 35, 66], ⟨236, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [49, 2, 17, 71, 50, 10], ⟨357, false, (223599/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [50, 3, 18, 72, 50], ⟨578, false, (465499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [51, 4, 19, 73, 71, 57, 30], ⟨179, true, (24487/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 59, 25, 69, 70, 66, 38], ⟨368, true, (15811/125000)⟩⟩]
def state14 : List Endpoint := [⟨368, true, (15811/125000)⟩, ⟨179, true, (24487/250000)⟩, ⟨578, false, (465499/1000000)⟩, ⟨357, false, (223599/500000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨579, true, (127957/1000000)⟩, ⟨578, true, (1017/4000)⟩, ⟨157, true, (28703/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [3, 24, 63, 65, 66, 44], ⟨136, true, (12201/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [4, 25, 64, 66, 65, 34], ⟨369, true, (181311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [54, 18, 0, 67, 15, 38, 75], ⟨16, true, (112091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [55, 19, 1, 68, 55], ⟨569, false, (239339/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [56, 9, 37, 23, 56], ⟨379, false, (327037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,1, true⟩, [57, 10, 38, 24, 17, 64], ⟨157, false, (141163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,9, false⟩, [58, 11, 39, 25, 53, 55], ⟨179, false, (65811/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 14, 68, 15, 50, 49, 85], ⟨27, true, (91359/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (91359/500000)⟩, ⟨179, false, (65811/200000)⟩, ⟨157, false, (141163/500000)⟩, ⟨379, false, (327037/1000000)⟩, ⟨569, false, (239339/500000)⟩, ⟨16, true, (112091/1000000)⟩, ⟨369, true, (181311/1000000)⟩, ⟨136, true, (12201/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 15, 69, 16, 84, 30, 5], ⟨67, true, (136747/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [5, 66, 14, 33, 86, 39, 24], ⟨37, true, (298167/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 67, 15, 34, 76, 9, 44], ⟨137, true, (50713/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 68, 16, 35, 75, 9], ⟨379, true, (1833/10000)⟩⟩, ⟨.polynomial 39, [4, 87, 80], ⟨25, true, (184359/500000)⟩⟩, ⟨.polynomial 40, [41, 88, 21], ⟨45, true, (175291/500000)⟩⟩, ⟨.polynomial 41, [90, 86, 25], ⟨48, true, (300829/1000000)⟩⟩, ⟨.polynomial 42, [6, 87, 73], ⟨78, true, (322747/1000000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (322747/1000000)⟩, ⟨48, true, (300829/1000000)⟩, ⟨45, true, (175291/500000)⟩, ⟨25, true, (184359/500000)⟩, ⟨379, true, (1833/10000)⟩, ⟨137, true, (50713/200000)⟩, ⟨37, true, (298167/1000000)⟩, ⟨67, true, (136747/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (322747/1000000)⟩, ⟨48, true, (300829/1000000)⟩, ⟨45, true, (175291/500000)⟩, ⟨25, true, (184359/500000)⟩, ⟨379, true, (1833/10000)⟩, ⟨137, true, (50713/200000)⟩, ⟨37, true, (298167/1000000)⟩, ⟨179, false, (65811/200000)⟩, ⟨157, false, (141163/500000)⟩, ⟨379, false, (327037/1000000)⟩, ⟨569, false, (239339/500000)⟩, ⟨369, true, (181311/1000000)⟩, ⟨368, true, (15811/125000)⟩, ⟨179, true, (24487/250000)⟩, ⟨578, false, (465499/1000000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨579, true, (127957/1000000)⟩, ⟨157, true, (28703/250000)⟩, ⟨457, true, (65189/500000)⟩, ⟨137, false, (219551/500000)⟩, ⟨37, false, (971/2000)⟩, ⟨135, false, (867067/1000000)⟩, ⟨13, true, (121111/1000000)⟩, ⟨358, true, (172481/1000000)⟩, ⟨39, true, (24043/125000)⟩, ⟨357, true, (59599/200000)⟩, ⟨347, true, (285017/1000000)⟩, ⟨59, true, (6391/40000)⟩, ⟨36, true, (223617/1000000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 35, 36, 45, 46, 50, 52, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [15, 51, 48], ⟨235, true, (300829/1000000)⟩⟩, ⟨.polynomial 3, [37, 5, 17], ⟨357, false, (110433/250000)⟩⟩, ⟨.polynomial 3, [38, 27, 6], ⟨579, false, (135847/500000)⟩⟩, ⟨.polynomial 44, [49, 15, 45], ⟨378, true, (39061/125000)⟩⟩, ⟨.polynomial 45, [16, 15, 44], ⟨389, true, (400799/1000000)⟩⟩, ⟨.polynomial 46, [23, 49, 22], ⟨145, true, (33819/100000)⟩⟩, ⟨.polynomial 48, [66, 53, 30, 5, 44], ⟨239, true, (34913/250000)⟩⟩, ⟨.polynomial 6, [66, 36, 29, 54, 28], ⟨39, true, (48967/250000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (48967/250000)⟩, ⟨239, true, (34913/250000)⟩, ⟨145, true, (33819/100000)⟩, ⟨389, true, (400799/1000000)⟩, ⟨378, true, (39061/125000)⟩, ⟨579, false, (135847/500000)⟩, ⟨357, false, (110433/250000)⟩, ⟨235, true, (300829/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [56, 12, 55, 54, 6], ⟨369, true, (92351/500000)⟩⟩, ⟨.polynomial 50, [12, 56, 36, 8, 47], ⟨259, true, (69357/200000)⟩⟩, ⟨.polynomial 9, [69, 53, 40, 57, 31], ⟨59, true, (85687/500000)⟩⟩, ⟨.polynomial 10, [68, 58, 0, 36, 49], ⟨579, true, (131901/1000000)⟩⟩, ⟨.polynomial 10, [50, 9, 69, 59, 37], ⟨59, false, (145637/250000)⟩⟩, ⟨.polynomial 51, [62, 58, 36, 7, 47], ⟨345, true, (73197/500000)⟩⟩, ⟨.polynomial 12, [36, 57, 69, 63, 46], ⟨15, true, (3077/25000)⟩⟩, ⟨.polynomial 61, [35, 12, 72, 19, 40], ⟨79, false, (77089/200000)⟩⟩]
def state18 : List Endpoint := [⟨79, false, (77089/200000)⟩, ⟨15, true, (3077/25000)⟩, ⟨345, true, (73197/500000)⟩, ⟨59, false, (145637/250000)⟩, ⟨579, true, (131901/1000000)⟩, ⟨59, true, (85687/500000)⟩, ⟨259, true, (69357/200000)⟩, ⟨369, true, (92351/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [42, 33, 41, 60, 35], ⟨457, true, (137637/1000000)⟩⟩, ⟨.polynomial 14, [42, 58, 63, 5, 26], ⟨567, true, (489/4000)⟩⟩, ⟨.polynomial 15, [10, 61, 73, 65, 5], ⟨139, true, (142061/1000000)⟩⟩, ⟨.polynomial 52, [66, 60, 10, 7, 29], ⟨379, true, (2902/15625)⟩⟩, ⟨.polynomial 53, [1, 59, 15, 33, 29], ⟨189, true, (160437/1000000)⟩⟩, ⟨.polynomial 54, [23, 33, 66, 49, 22, 69, 58], ⟨346, true, (106239/1000000)⟩⟩, ⟨.polynomial 20, [79, 34, 22, 70, 78, 68, 36], ⟨36, true, (228401/1000000)⟩⟩, ⟨.polynomial 55, [8, 3, 66, 29, 78, 48, 42], ⟨59, true, (44581/250000)⟩⟩]
def state19 : List Endpoint := [⟨59, true, (44581/250000)⟩, ⟨36, true, (228401/1000000)⟩, ⟨346, true, (106239/1000000)⟩, ⟨189, true, (160437/1000000)⟩, ⟨379, true, (2902/15625)⟩, ⟨139, true, (142061/1000000)⟩, ⟨567, true, (489/4000)⟩, ⟨457, true, (137637/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [46, 12, 5, 81, 79, 49, 32], ⟨39, true, (201539/1000000)⟩⟩, ⟨.polynomial 23, [84, 66, 1, 71, 0, 7, 61], ⟨67, true, (140459/1000000)⟩⟩, ⟨.polynomial 63, [28, 68, 71, 0, 27, 8, 63], ⟨467, true, (4703/50000)⟩⟩, ⟨.polynomial 56, [26, 68, 17, 73, 20, 9, 63], ⟨267, true, (51329/500000)⟩⟩, ⟨.polynomial 64, [48, 12, 8], ⟨39, false, (685217/1000000)⟩⟩, ⟨.polynomial 29, [86, 3, 11], ⟨56, true, (355709/1000000)⟩⟩, ⟨.polynomial 30, [4, 84, 72], ⟨78, true, (326459/1000000)⟩⟩, ⟨.polynomial 58, [9, 77, 4], ⟨347, true, (293299/1000000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (293299/1000000)⟩, ⟨78, true, (326459/1000000)⟩, ⟨56, true, (355709/1000000)⟩, ⟨39, false, (685217/1000000)⟩, ⟨267, true, (51329/500000)⟩, ⟨467, true, (4703/50000)⟩, ⟨67, true, (140459/1000000)⟩, ⟨39, true, (201539/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨347, true, (293299/1000000)⟩, ⟨78, true, (326459/1000000)⟩, ⟨56, true, (355709/1000000)⟩, ⟨39, false, (685217/1000000)⟩, ⟨267, true, (51329/500000)⟩, ⟨467, true, (4703/50000)⟩, ⟨59, true, (44581/250000)⟩, ⟨36, true, (228401/1000000)⟩, ⟨189, true, (160437/1000000)⟩, ⟨379, true, (2902/15625)⟩, ⟨139, true, (142061/1000000)⟩, ⟨567, true, (489/4000)⟩, ⟨457, true, (137637/1000000)⟩, ⟨15, true, (3077/25000)⟩, ⟨345, true, (73197/500000)⟩, ⟨579, true, (131901/1000000)⟩, ⟨369, true, (92351/500000)⟩, ⟨378, true, (39061/125000)⟩, ⟨137, true, (50713/200000)⟩, ⟨37, true, (298167/1000000)⟩, ⟨179, false, (65811/200000)⟩, ⟨157, true, (28703/250000)⟩, ⟨137, false, (219551/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 23, 28, 37, 38, 39, 49, 51, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [39, 37, 11], ⟨357, true, (1233/4000)⟩⟩, ⟨.polynomial 65, [40, 28, 17], ⟨569, false, (475287/1000000)⟩⟩, ⟨.polynomial 33, [29, 11, 17], ⟨357, false, (2721/6250)⟩⟩, ⟨.polynomial 33, [2, 30, 18], ⟨379, false, (156419/500000)⟩⟩, ⟨.polynomial 66, [26, 13, 24], ⟨139, false, (582429/1000000)⟩⟩, ⟨.polynomial 67, [17, 40, 26], ⟨145, true, (345449/1000000)⟩⟩, ⟨.polynomial 34, [17, 21, 38], ⟨569, true, (347151/1000000)⟩⟩, ⟨.polynomial 59, [26, 3], ⟨39, true, (103493/500000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (103493/500000)⟩, ⟨569, true, (347151/1000000)⟩, ⟨145, true, (345449/1000000)⟩, ⟨139, false, (582429/1000000)⟩, ⟨379, false, (156419/500000)⟩, ⟨357, false, (2721/6250)⟩, ⟨569, false, (475287/1000000)⟩, ⟨357, true, (1233/4000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [10, 6], ⟨69, true, (95223/500000)⟩⟩, ⟨.polynomial 36, [26, 6], ⟨358, true, (179501/1000000)⟩⟩, ⟨.polynomial 37, [23], ⟨13, true, (3077/25000)⟩⟩, ⟨.polynomial 60, [25], ⟨135, false, (426803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [41, 11, 59, 31, 41], ⟨37, false, (95049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [42, 12, 60, 32, 2, 1], ⟨137, false, (419549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [43, 13, 61, 33, 27, 54], ⟨157, true, (116921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [44, 14, 62, 34, 61, 5], ⟨578, true, (52623/200000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (52623/200000)⟩, ⟨157, true, (116921/1000000)⟩, ⟨137, false, (419549/1000000)⟩, ⟨37, false, (95049/200000)⟩, ⟨135, false, (426803/500000)⟩, ⟨13, true, (3077/25000)⟩, ⟨358, true, (179501/1000000)⟩, ⟨69, true, (95223/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [45, 15, 63, 35, 22, 54], ⟨579, true, (2727/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [45, 1, 18, 64, 45], ⟨578, false, (114259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [46, 2, 19, 65, 63, 52, 26], ⟨179, true, (20031/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [42, 24, 23, 61, 62, 60, 36], ⟨368, true, (127191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [8, 5, 38, 19, 34, 14], ⟨457, true, (72399/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 32, 58, 60, 61, 39], ⟨136, true, (40483/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [19, 33, 59, 61, 60, 31], ⟨369, true, (46981/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [50, 16, 0, 62, 12, 36, 68], ⟨16, true, (57187/500000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (57187/500000)⟩, ⟨369, true, (46981/250000)⟩, ⟨136, true, (40483/200000)⟩, ⟨457, true, (72399/500000)⟩, ⟨368, true, (127191/1000000)⟩, ⟨179, true, (20031/200000)⟩, ⟨578, false, (114259/250000)⟩, ⟨579, true, (2727/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [51, 17, 1, 63, 51], ⟨569, false, (94413/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 8, 34, 24, 14, 38, 70], ⟨17, true, (52933/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [53, 9, 35, 25, 53], ⟨379, false, (308389/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,1, true⟩, [54, 10, 36, 26, 15, 61], ⟨157, false, (255549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 13, 63, 7, 76, 30, 4], ⟨67, true, (17603/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [4, 61, 12, 40, 78, 36, 21], ⟨37, true, (77279/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 62, 13, 41, 70, 8, 40], ⟨137, true, (268229/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 63, 14, 42, 69, 8], ⟨379, true, (95501/500000)⟩⟩]
def state24 : List Endpoint := [⟨379, true, (95501/500000)⟩, ⟨137, true, (268229/1000000)⟩, ⟨37, true, (77279/250000)⟩, ⟨67, true, (17603/125000)⟩, ⟨157, false, (255549/1000000)⟩, ⟨379, false, (308389/1000000)⟩, ⟨17, true, (52933/500000)⟩, ⟨569, false, (94413/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨379, true, (95501/500000)⟩, ⟨137, true, (268229/1000000)⟩, ⟨37, true, (77279/250000)⟩, ⟨67, true, (17603/125000)⟩, ⟨157, false, (255549/1000000)⟩, ⟨379, false, (308389/1000000)⟩, ⟨17, true, (52933/500000)⟩, ⟨569, false, (94413/200000)⟩, ⟨369, true, (46981/250000)⟩, ⟨457, true, (72399/500000)⟩, ⟨368, true, (127191/1000000)⟩, ⟨179, true, (20031/200000)⟩, ⟨578, false, (114259/250000)⟩, ⟨579, true, (2727/20000)⟩, ⟨157, true, (116921/1000000)⟩, ⟨137, false, (419549/1000000)⟩, ⟨37, false, (95049/200000)⟩, ⟨135, false, (426803/500000)⟩, ⟨13, true, (3077/25000)⟩, ⟨358, true, (179501/1000000)⟩, ⟨69, true, (95223/500000)⟩, ⟨139, false, (582429/1000000)⟩, ⟨357, true, (1233/4000)⟩, ⟨347, true, (293299/1000000)⟩, ⟨39, false, (685217/1000000)⟩, ⟨59, true, (44581/250000)⟩, ⟨139, true, (142061/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 27, 31, 32, 35, 38, 42, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [2, 46, 22], ⟨35, true, (355183/500000)⟩⟩, ⟨.polynomial 42, [4, 44, 36], ⟨78, true, (40853/125000)⟩⟩, ⟨.polynomial 69, [45, 22, 35], ⟨89, true, (188223/500000)⟩⟩, ⟨.polynomial 3, [32, 3, 16], ⟨357, false, (425637/1000000)⟩⟩, ⟨.polynomial 3, [33, 26, 4], ⟨579, false, (253737/1000000)⟩⟩, ⟨.polynomial 44, [44, 15, 40], ⟨378, true, (313191/1000000)⟩⟩, ⟨.polynomial 45, [16, 14, 39], ⟨389, true, (81623/200000)⟩⟩, ⟨.polynomial 46, [16, 44, 21], ⟨145, true, (354719/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (354719/1000000)⟩, ⟨389, true, (81623/200000)⟩, ⟨378, true, (313191/1000000)⟩, ⟨579, false, (253737/1000000)⟩, ⟨357, false, (425637/1000000)⟩, ⟨89, true, (188223/500000)⟩, ⟨78, true, (40853/125000)⟩, ⟨35, true, (355183/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [7, 52, 26, 33, 32], ⟨15, true, (32111/250000)⟩⟩, ⟨.polynomial 6, [8, 35, 27, 49, 26], ⟨39, true, (218289/1000000)⟩⟩, ⟨.polynomial 7, [51, 10, 50, 49, 6], ⟨369, true, (193369/1000000)⟩⟩, ⟨.polynomial 9, [10, 47, 2, 51, 28], ⟨59, true, (181821/1000000)⟩⟩, ⟨.polynomial 10, [58, 52, 0, 34, 43], ⟨579, true, (6879/50000)⟩⟩, ⟨.polynomial 10, [44, 8, 59, 53, 35], ⟨59, false, (512107/1000000)⟩⟩, ⟨.polynomial 51, [56, 52, 33, 6, 42], ⟨345, true, (76379/500000)⟩⟩, ⟨.polynomial 12, [33, 51, 59, 57, 36], ⟨15, true, (32617/250000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (32617/250000)⟩, ⟨345, true, (76379/500000)⟩, ⟨59, false, (512107/1000000)⟩, ⟨579, true, (6879/50000)⟩, ⟨59, true, (181821/1000000)⟩, ⟨369, true, (193369/1000000)⟩, ⟨39, true, (218289/1000000)⟩, ⟨15, true, (32111/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [62, 17, 22, 38, 32], ⟨157, true, (24231/200000)⟩⟩, ⟨.polynomial 61, [33, 12, 63, 17, 39], ⟨79, false, (166787/500000)⟩⟩, ⟨.polynomial 13, [41, 1, 40, 55, 33], ⟨457, true, (6121/40000)⟩⟩, ⟨.polynomial 14, [41, 53, 58, 6, 24], ⟨567, true, (134447/1000000)⟩⟩, ⟨.polynomial 15, [10, 56, 64, 60, 6], ⟨139, true, (82837/500000)⟩⟩, ⟨.polynomial 52, [61, 55, 10, 8, 28], ⟨379, true, (96539/500000)⟩⟩, ⟨.polynomial 53, [1, 54, 15, 33, 27], ⟨189, true, (22813/125000)⟩⟩, ⟨.polynomial 20, [69, 33, 21, 64, 68, 62, 35], ⟨36, true, (233603/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (233603/1000000)⟩, ⟨189, true, (22813/125000)⟩, ⟨379, true, (96539/500000)⟩, ⟨139, true, (82837/500000)⟩, ⟨567, true, (134447/1000000)⟩, ⟨457, true, (6121/40000)⟩, ⟨79, false, (166787/500000)⟩, ⟨157, true, (24231/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [8, 2, 60, 26, 68, 46, 39], ⟨59, true, (196891/1000000)⟩⟩, ⟨.polynomial 62, [43, 12, 4, 71, 69, 47, 29], ⟨39, true, (119367/500000)⟩⟩, ⟨.polynomial 23, [25, 60, 1, 65, 0, 6, 55], ⟨67, true, (154679/1000000)⟩⟩, ⟨.polynomial 24, [26, 62, 49, 70, 73, 37, 43], ⟨568, true, (224221/1000000)⟩⟩, ⟨.polynomial 25, [27, 60, 50, 25, 74, 21, 55], ⟨37, true, (77709/250000)⟩⟩, ⟨.polynomial 72, [0, 75, 51], ⟨35, true, (356043/500000)⟩⟩, ⟨.polynomial 64, [46, 12, 8], ⟨39, false, (615741/1000000)⟩⟩, ⟨.polynomial 29, [77, 4, 11], ⟨56, true, (191063/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (191063/500000)⟩, ⟨39, false, (615741/1000000)⟩, ⟨35, true, (356043/500000)⟩, ⟨37, true, (77709/250000)⟩, ⟨568, true, (224221/1000000)⟩, ⟨67, true, (154679/1000000)⟩, ⟨39, true, (119367/500000)⟩, ⟨59, true, (196891/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨56, true, (191063/500000)⟩, ⟨39, false, (615741/1000000)⟩, ⟨35, true, (356043/500000)⟩, ⟨37, true, (77709/250000)⟩, ⟨568, true, (224221/1000000)⟩, ⟨67, true, (154679/1000000)⟩, ⟨39, true, (119367/500000)⟩, ⟨59, true, (196891/1000000)⟩, ⟨36, true, (233603/1000000)⟩, ⟨189, true, (22813/125000)⟩, ⟨379, true, (96539/500000)⟩, ⟨139, true, (82837/500000)⟩, ⟨567, true, (134447/1000000)⟩, ⟨457, true, (6121/40000)⟩, ⟨157, true, (24231/200000)⟩, ⟨15, true, (32617/250000)⟩, ⟨345, true, (76379/500000)⟩, ⟨579, true, (6879/50000)⟩, ⟨378, true, (313191/1000000)⟩, ⟨137, true, (268229/1000000)⟩, ⟨357, true, (1233/4000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 26, 33, 54, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [0, 33, 4], ⟨58, true, (699347/1000000)⟩⟩, ⟨.polynomial 30, [6, 34, 27], ⟨78, true, (340679/1000000)⟩⟩, ⟨.polynomial 74, [22, 21, 16], ⟨135, true, (348817/500000)⟩⟩, ⟨.polynomial 32, [35, 33, 15], ⟨357, true, (320447/1000000)⟩⟩, ⟨.polynomial 33, [26, 14, 21], ⟨357, false, (422331/1000000)⟩⟩, ⟨.polynomial 67, [18, 33, 19], ⟨145, true, (18359/50000)⟩⟩, ⟨.polynomial 34, [18, 23, 31], ⟨569, true, (365027/1000000)⟩⟩, ⟨.polynomial 36, [25, 2], ⟨358, true, (91947/500000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (91947/500000)⟩, ⟨569, true, (365027/1000000)⟩, ⟨145, true, (18359/50000)⟩, ⟨357, false, (422331/1000000)⟩, ⟨357, true, (320447/1000000)⟩, ⟨135, true, (348817/500000)⟩, ⟨78, true, (340679/1000000)⟩, ⟨58, true, (699347/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [23], ⟨13, true, (32617/250000)⟩⟩, ⟨.polynomial 60, [25], ⟨135, false, (423621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [34, 6, 45, 13, 1, 0], ⟨137, false, (79979/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [35, 7, 46, 14, 26, 8], ⟨157, true, (121721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [36, 8, 47, 15, 11, 4], ⟨578, true, (275193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [37, 9, 48, 16, 20, 44], ⟨579, true, (7281/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [37, 1, 12, 49, 48, 41, 23], ⟨179, true, (3203/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [5, 3, 34, 11, 31, 9], ⟨457, true, (80411/500000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (80411/500000)⟩, ⟨179, true, (3203/31250)⟩, ⟨579, true, (7281/50000)⟩, ⟨578, true, (275193/1000000)⟩, ⟨157, true, (121721/1000000)⟩, ⟨137, false, (79979/200000)⟩, ⟨135, false, (423621/500000)⟩, ⟨13, true, (32617/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [11, 28, 46, 48, 13, 35], ⟨136, true, (212689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [12, 29, 47, 49, 48, 27], ⟨369, true, (9767/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [40, 11, 0, 50, 42, 25], ⟨56, false, (516543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [41, 12, 1, 51, 41], ⟨569, false, (464649/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [42, 6, 30, 16, 42], ⟨379, false, (143461/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [1, 46, 7, 33, 23, 29, 27], ⟨37, true, (41357/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [2, 47, 8, 34, 19, 5, 33], ⟨137, true, (1793/6250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [3, 48, 9, 35, 54, 5], ⟨379, true, (200123/1000000)⟩⟩]
def state31 : List Endpoint := [⟨379, true, (200123/1000000)⟩, ⟨137, true, (1793/6250)⟩, ⟨37, true, (41357/125000)⟩, ⟨379, false, (143461/500000)⟩, ⟨569, false, (464649/1000000)⟩, ⟨56, false, (516543/1000000)⟩, ⟨369, true, (9767/50000)⟩, ⟨136, true, (212689/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [2, 59, 20], ⟨35, true, (744303/1000000)⟩⟩, ⟨.polynomial 2, [21, 2, 13], ⟨135, true, (91131/125000)⟩⟩, ⟨.polynomial 3, [48, 2, 12], ⟨357, false, (203623/500000)⟩⟩, ⟨.polynomial 3, [49, 23, 3], ⟨579, false, (232419/1000000)⟩⟩, ⟨.polynomial 46, [12, 56, 16], ⟨145, true, (375543/1000000)⟩⟩, ⟨.polynomial 75, [41, 15, 54], ⟨569, true, (373067/1000000)⟩⟩, ⟨.polynomial 70, [5, 64, 21, 37, 31], ⟨15, true, (19267/125000)⟩⟩, ⟨.polynomial 6, [6, 42, 22, 62, 21], ⟨39, true, (126207/500000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (126207/500000)⟩, ⟨15, true, (19267/125000)⟩, ⟨569, true, (373067/1000000)⟩, ⟨145, true, (375543/1000000)⟩, ⟨579, false, (232419/1000000)⟩, ⟨357, false, (203623/500000)⟩, ⟨135, true, (91131/125000)⟩, ⟨35, true, (744303/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨39, true, (126207/500000)⟩, ⟨15, true, (19267/125000)⟩, ⟨569, true, (373067/1000000)⟩, ⟨145, true, (375543/1000000)⟩, ⟨579, false, (232419/1000000)⟩, ⟨357, false, (203623/500000)⟩, ⟨135, true, (91131/125000)⟩, ⟨35, true, (744303/1000000)⟩, ⟨379, true, (200123/1000000)⟩, ⟨37, true, (41357/125000)⟩, ⟨379, false, (143461/500000)⟩, ⟨569, false, (464649/1000000)⟩, ⟨56, false, (516543/1000000)⟩, ⟨179, true, (3203/31250)⟩, ⟨137, false, (79979/200000)⟩, ⟨135, false, (423621/500000)⟩, ⟨13, true, (32617/250000)⟩, ⟨358, true, (91947/500000)⟩, ⟨357, true, (320447/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 21, 22, 23, 24, 28, 53, 54, 56, 57, 59, 61, 62, 63, 64, 66, 67] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 76, [20, 14, 6, 8, 18], ⟨139, false, (484377/1000000)⟩⟩, ⟨.polynomial 7, [28, 9, 27, 26, 6], ⟨369, true, (25523/125000)⟩⟩, ⟨.polynomial 8, [3, 20, 31, 8, 23], ⟨157, true, (133707/1000000)⟩⟩, ⟨.polynomial 9, [10, 26, 4, 29, 18], ⟨59, true, (207957/1000000)⟩⟩, ⟨.polynomial 10, [33, 30, 0, 22, 25], ⟨579, true, (29933/200000)⟩⟩, ⟨.polynomial 10, [26, 9, 34, 31, 23], ⟨59, false, (217153/500000)⟩⟩, ⟨.polynomial 51, [12, 30, 23, 9, 25], ⟨345, true, (8153/50000)⟩⟩, ⟨.polynomial 12, [23, 30, 35, 13, 6], ⟨15, true, (82513/500000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (82513/500000)⟩, ⟨345, true, (8153/50000)⟩, ⟨59, false, (217153/500000)⟩, ⟨579, true, (29933/200000)⟩, ⟨59, true, (207957/1000000)⟩, ⟨157, true, (133707/1000000)⟩, ⟨369, true, (25523/125000)⟩, ⟨139, false, (484377/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 14, [26, 30, 33, 3, 18], ⟨567, true, (152377/1000000)⟩⟩, ⟨.polynomial 15, [9, 32, 37, 35, 3], ⟨139, true, (10133/50000)⟩⟩, ⟨.polynomial 77, [0, 32, 8, 23, 20], ⟨169, true, (34657/250000)⟩⟩, ⟨.polynomial 78, [36, 7, 33, 18, 9, 40, 23], ⟨379, true, (208209/1000000)⟩⟩, ⟨.polynomial 55, [4, 0, 35, 21, 40, 30, 26], ⟨59, true, (23739/100000)⟩⟩, ⟨.polynomial 79, [20, 2, 5, 11, 29, 15, 28], ⟨69, true, (54751/250000)⟩⟩, ⟨.polynomial 80, [21, 36, 32, 0, 43, 12, 25], ⟨37, true, (340877/1000000)⟩⟩, ⟨.polynomial 81, [21, 37, 12, 13, 33, 4, 26], ⟨137, true, (7507/25000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (7507/25000)⟩, ⟨37, true, (340877/1000000)⟩, ⟨69, true, (54751/250000)⟩, ⟨59, true, (23739/100000)⟩, ⟨379, true, (208209/1000000)⟩, ⟨169, true, (34657/250000)⟩, ⟨139, true, (10133/50000)⟩, ⟨567, true, (152377/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 74, [34, 0, 13], ⟨135, true, (377217/500000)⟩⟩, ⟨.polynomial 32, [44, 42, 8], ⟨357, true, (338377/1000000)⟩⟩, ⟨.polynomial 33, [0, 6, 13], ⟨359, true, (696251/1000000)⟩⟩, ⟨.polynomial 60, [12], ⟨135, false, (41847/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [41, 2, 49, 5, 12, 3], ⟨157, true, (71879/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [42, 3, 50, 6, 8, 2], ⟨579, true, (165521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [2, 1, 6, 4, 2], ⟨357, false, (196451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,9, false⟩, [3, 2, 7, 5, 43, 13], ⟨379, false, (1483/6250)⟩⟩]
def state35 : List Endpoint := [⟨379, false, (1483/6250)⟩, ⟨357, false, (196451/500000)⟩, ⟨579, true, (165521/1000000)⟩, ⟨157, true, (71879/500000)⟩, ⟨135, false, (41847/50000)⟩, ⟨359, true, (696251/1000000)⟩, ⟨357, true, (338377/1000000)⟩, ⟨135, true, (377217/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨379, false, (1483/6250)⟩, ⟨357, false, (196451/500000)⟩, ⟨579, true, (165521/1000000)⟩, ⟨567, true, (152377/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 15, 46, 49, 51] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 7,9, true⟩, [1, 3, 5, 6, 0, 2], ⟨679, false, (85773/1000000)⟩⟩]
def state36 : List Endpoint := [⟨679, false, (85773/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 5) (u := 0) (low := (93/1000)) (high := (85773/1000000))
    hstate36 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmp
