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

/-! The scalar contradiction of the CR/FS route BoundsRpmmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmmmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht4 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,8) true (342555187889/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((342555187889/605000000000))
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (-1,[789, 25]), (-1,[289, 57]), (1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (5,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 8 9 2 3 5 6
def clause : Clause := [[(-1,[235, 689]), (-1,[356, 289]), (1,[256, 389]), (-1,[236, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 6 0 2 5 8
def clause : Clause := [[(-1,[25, 368]), (1,[258, 36]), (-1,[58, 236]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by
      have h := p.upper_area.1
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.2
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 66, 22], ⟨78, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [78, 66, 76, 72, 14], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [76, 67, 0, 69, 16], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 3, [80, 41, 76, 61, 15], ⟨235, true, (115537/1000000)⟩⟩, ⟨.polynomial 4, [70, 54, 69, 55, 18], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [72, 25, 70, 30, 6], ⟨59, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [4, 44, 71, 64, 13], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 7, [72, 25, 69, 2, 6], ⟨568, true, (22227/200000)⟩⟩]
def state0 : List Endpoint := [⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨235, true, (115537/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨78, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 74, 39, 83, 62, 75, 19], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 9, [56, 3, 25, 84, 55, 75, 19], ⟨279, true, (23381/250000)⟩⟩, ⟨.polynomial 10, [51, 65, 37, 70, 50, 66, 19], ⟨136, true, (38003/250000)⟩⟩, ⟨.polynomial 11, [51, 64, 34, 71, 48, 66, 20], ⟨369, true, (112813/1000000)⟩⟩, ⟨.polynomial 12, [88, 52, 67, 85, 81, 8, 18], ⟨26, true, (132323/1000000)⟩⟩, ⟨.polynomial 13, [31, 86, 74, 53, 75, 52, 18], ⟨67, true, (128681/1000000)⟩⟩, ⟨.polynomial 14, [69, 51, 42, 10, 67, 54, 20], ⟨269, true, (108827/1000000)⟩⟩, ⟨.polynomial 15, [90, 46, 66, 85, 81, 71, 18], ⟨27, true, (128681/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (128681/1000000)⟩, ⟨269, true, (108827/1000000)⟩, ⟨67, true, (128681/1000000)⟩, ⟨26, true, (132323/1000000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨279, true, (23381/250000)⟩, ⟨127, true, (33103/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 11, 47, 81, 80, 48, 17], ⟨47, true, (25433/250000)⟩⟩, ⟨.polynomial 17, [4, 86, 72], ⟨24, true, (318323/1000000)⟩⟩, ⟨.polynomial 18, [2, 84, 69], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 19, [2, 85, 52], ⟨45, true, (71933/250000)⟩⟩, ⟨.polynomial 20, [86, 6, 44], ⟨56, true, (314681/1000000)⟩⟩, ⟨.polynomial 21, [7, 83, 39], ⟨78, true, (314681/1000000)⟩⟩, ⟨.polynomial 22, [74, 70, 14], ⟨258, true, (59427/200000)⟩⟩, ⟨.polynomial 23, [74, 13, 44], ⟨259, true, (69881/250000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (69881/250000)⟩, ⟨258, true, (59427/200000)⟩, ⟨78, true, (314681/1000000)⟩, ⟨56, true, (314681/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨47, true, (25433/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 9, 41], ⟨289, true, (294827/1000000)⟩⟩, ⟨.polynomial 25, [48, 27], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 26, [60], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 27, [72], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [43, 83, 97, 15, 42, 39], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [43, 80, 95, 13, 27, 39], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [44, 81, 96, 14, 45, 39], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [45, 82, 97, 15, 103, 90, 3], ⟨137, false, (250787/500000)⟩⟩]
def state3 : List Endpoint := [⟨137, false, (250787/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨289, true, (294827/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [46, 83, 98, 16, 97, 9], ⟨578, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 57, 19, 99, 101, 65, 62], ⟨478, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 26, 96, 13, 111, 30, 92], ⟨236, true, (95391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [45, 2, 13, 101, 112, 31, 93], ⟨237, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [46, 3, 14, 102, 48, 41], ⟨378, false, (256541/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [7, 55, 99, 23, 17, 70, 69], ⟨456, true, (24383/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [8, 56, 100, 24, 103, 5], ⟨568, true, (122887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [8, 69, 88, 94, 97, 81, 74], ⟨368, true, (60987/500000)⟩⟩]
def state4 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨568, true, (122887/1000000)⟩, ⟨456, true, (24383/200000)⟩, ⟨378, false, (256541/500000)⟩, ⟨237, true, (101091/1000000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨578, true, (133587/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨568, true, (122887/1000000)⟩, ⟨456, true, (24383/200000)⟩, ⟨378, false, (256541/500000)⟩, ⟨237, true, (101091/1000000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨578, true, (133587/1000000)⟩, ⟨137, false, (250787/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨289, true, (294827/1000000)⟩, ⟨259, true, (69881/250000)⟩, ⟨56, true, (314681/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨127, true, (33103/250000)⟩, ⟨38, true, (55607/500000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 28, 29, 31, 33, 37, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 66, 70, 71, 72, 73, 76, 79, 80, 82, 83, 84, 85, 87, 88, 91, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 112, 113, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [32, 47, 22, 61, 5, 54, 21], ⟨367, true, (99803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [31, 3, 55, 57, 78, 20, 19], ⟨26, true, (20653/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [31, 3, 2, 56, 6, 63, 61], ⟨267, true, (6239/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [32, 4, 3, 57, 66, 19, 18], ⟨269, true, (165137/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [7, 45, 4, 3, 78, 73, 28], ⟨16, true, (95811/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [8, 46, 5, 4, 63, 56, 55], ⟨456, true, (126713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [33, 53, 55, 57, 25, 24, 82], ⟨27, true, (20653/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 54, 56, 58, 80, 24, 2], ⟨67, true, (16159/125000)⟩⟩]
def state5 : List Endpoint := [⟨67, true, (16159/125000)⟩, ⟨27, true, (20653/125000)⟩, ⟨456, true, (126713/1000000)⟩, ⟨16, true, (95811/1000000)⟩, ⟨269, true, (165137/1000000)⟩, ⟨267, true, (6239/50000)⟩, ⟨26, true, (20653/125000)⟩, ⟨367, true, (99803/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 55, 57, 59, 38, 21], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [34, 48, 52, 16, 81, 33, 77], ⟨17, true, (47449/500000)⟩⟩, ⟨.polynomial 28, [80, 48], ⟨258, true, (322933/1000000)⟩⟩, ⟨.polynomial 29, [9, 84, 73], ⟨24, true, (43903/125000)⟩⟩, ⟨.polynomial 30, [5, 83, 73], ⟨25, true, (43903/125000)⟩⟩, ⟨.polynomial 31, [84, 5, 58], ⟨56, true, (39409/125000)⟩⟩, ⟨.polynomial 32, [6, 81, 55], ⟨78, true, (39409/125000)⟩⟩, ⟨.polynomial 33, [77, 12, 63], ⟨247, true, (15539/50000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (15539/50000)⟩, ⟨78, true, (39409/125000)⟩, ⟨56, true, (39409/125000)⟩, ⟨25, true, (43903/125000)⟩, ⟨24, true, (43903/125000)⟩, ⟨258, true, (322933/1000000)⟩, ⟨17, true, (47449/500000)⟩, ⟨347, false, (36313/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [13, 76, 57], ⟨278, true, (15539/50000)⟩⟩, ⟨.polynomial 35, [77, 13, 57], ⟨289, true, (351137/1000000)⟩⟩, ⟨.polynomial 36, [74, 72, 12], ⟨345, true, (312713/1000000)⟩⟩, ⟨.polynomial 37, [73, 19, 20], ⟨358, true, (337861/1000000)⟩⟩, ⟨.polynomial 38, [19, 20, 61], ⟨378, true, (314777/1000000)⟩⟩, ⟨.polynomial 39, [21, 41, 61], ⟨389, true, (327787/1000000)⟩⟩, ⟨.polynomial 40, [29, 65, 61], ⟨589, true, (319587/1000000)⟩⟩, ⟨.polynomial 1, [100, 93, 10, 46, 60], ⟨28, true, (118201/1000000)⟩⟩]
def state7 : List Endpoint := [⟨28, true, (118201/1000000)⟩, ⟨589, true, (319587/1000000)⟩, ⟨389, true, (327787/1000000)⟩, ⟨378, true, (314777/1000000)⟩, ⟨358, true, (337861/1000000)⟩, ⟨345, true, (312713/1000000)⟩, ⟨289, true, (351137/1000000)⟩, ⟨278, true, (15539/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 2, [100, 94, 0, 96, 62], ⟨18, true, (10947/100000)⟩⟩, ⟨.polynomial 3, [102, 5, 100, 89, 61], ⟨235, true, (25041/200000)⟩⟩, ⟨.polynomial 4, [97, 15, 96, 87, 64], ⟨578, true, (17133/125000)⟩⟩, ⟨.polynomial 5, [99, 4, 97, 73, 53], ⟨59, true, (28077/250000)⟩⟩, ⟨.polynomial 41, [102, 77, 18, 85, 36], ⟨14, true, (97543/1000000)⟩⟩, ⟨.polynomial 42, [86, 71, 81, 78, 37], ⟨149, true, (95937/1000000)⟩⟩, ⟨.polynomial 6, [6, 10, 100, 94, 61], ⟨38, true, (124477/1000000)⟩⟩, ⟨.polynomial 7, [101, 72, 98, 4, 41], ⟨568, true, (30851/250000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (30851/250000)⟩, ⟨38, true, (124477/1000000)⟩, ⟨149, true, (95937/1000000)⟩, ⟨14, true, (97543/1000000)⟩, ⟨59, true, (28077/250000)⟩, ⟨578, true, (17133/125000)⟩, ⟨235, true, (25041/200000)⟩, ⟨18, true, (10947/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨568, true, (30851/250000)⟩, ⟨38, true, (124477/1000000)⟩, ⟨149, true, (95937/1000000)⟩, ⟨14, true, (97543/1000000)⟩, ⟨59, true, (28077/250000)⟩, ⟨235, true, (25041/200000)⟩, ⟨18, true, (10947/100000)⟩, ⟨28, true, (118201/1000000)⟩, ⟨589, true, (319587/1000000)⟩, ⟨389, true, (327787/1000000)⟩, ⟨378, true, (314777/1000000)⟩, ⟨345, true, (312713/1000000)⟩, ⟨289, true, (351137/1000000)⟩, ⟨278, true, (15539/50000)⟩, ⟨247, true, (15539/50000)⟩, ⟨78, true, (39409/125000)⟩, ⟨56, true, (39409/125000)⟩, ⟨25, true, (43903/125000)⟩, ⟨24, true, (43903/125000)⟩, ⟨17, true, (47449/500000)⟩, ⟨347, false, (36313/62500)⟩, ⟨27, true, (20653/125000)⟩, ⟨456, true, (126713/1000000)⟩, ⟨267, true, (6239/50000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 29, 37, 38, 41, 43, 44, 46, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [13, 4, 43, 17, 12, 71, 38], ⟨279, true, (14293/125000)⟩⟩, ⟨.polynomial 43, [11, 5, 44, 76, 10, 72, 39], ⟨379, true, (24029/200000)⟩⟩, ⟨.polynomial 44, [77, 65, 59, 20, 18, 69, 39], ⟨36, true, (36759/250000)⟩⟩, ⟨.polynomial 45, [6, 59, 55, 78, 22, 14, 31], ⟨47, true, (21697/200000)⟩⟩, ⟨.polynomial 13, [49, 79, 19, 61, 72, 60, 38], ⟨67, true, (67271/500000)⟩⟩, ⟨.polynomial 46, [10, 49, 62, 17, 29, 13, 38], ⟨256, true, (3387/31250)⟩⟩, ⟨.polynomial 20, [77, 1, 54], ⟨56, true, (160271/500000)⟩⟩, ⟨.polynomial 21, [2, 75, 52], ⟨78, true, (160271/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (160271/500000)⟩, ⟨56, true, (160271/500000)⟩, ⟨256, true, (3387/31250)⟩, ⟨67, true, (67271/500000)⟩, ⟨47, true, (21697/200000)⟩, ⟨36, true, (36759/250000)⟩, ⟨379, true, (24029/200000)⟩, ⟨279, true, (14293/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [2, 69, 8], ⟨258, true, (81197/250000)⟩⟩, ⟨.polynomial 23, [71, 8, 55], ⟨259, true, (37543/125000)⟩⟩, ⟨.polynomial 47, [66, 8, 56], ⟨359, true, (61229/200000)⟩⟩, ⟨.polynomial 48, [58, 38], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 27, [23], ⟨135, false, (687287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [55, 75, 84, 34, 20, 51], ⟨78, false, (624291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [56, 76, 85, 35, 88, 80, 1], ⟨137, false, (476949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [57, 77, 86, 36, 12, 39, 72], ⟨367, true, (20121/200000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (20121/200000)⟩, ⟨137, false, (476949/1000000)⟩, ⟨78, false, (624291/1000000)⟩, ⟨135, false, (687287/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨359, true, (61229/200000)⟩, ⟨259, true, (37543/125000)⟩, ⟨258, true, (81197/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 78, 87, 37, 86, 7], ⟨578, true, (68657/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 71, 88, 13, 86, 19, 66], ⟨179, true, (18679/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 18, 86, 11, 95, 23, 83], ⟨236, true, (96417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 2, 11, 90, 96, 24, 84], ⟨237, true, (104777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 3, 12, 91, 60, 54], ⟨378, false, (256521/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 66, 89, 16, 91, 4], ⟨568, true, (387/3125)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [48, 73, 45, 85, 87, 80, 32], ⟨368, true, (31887/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [58, 45, 80, 82, 100, 41, 40], ⟨26, true, (35289/200000)⟩⟩]
def state11 : List Endpoint := [⟨26, true, (35289/200000)⟩, ⟨368, true, (31887/250000)⟩, ⟨568, true, (387/3125)⟩, ⟨378, false, (256521/500000)⟩, ⟨237, true, (104777/1000000)⟩, ⟨236, true, (96417/1000000)⟩, ⟨179, true, (18679/200000)⟩, ⟨578, true, (68657/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 46, 81, 83, 4, 38, 86], ⟨267, true, (6539/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [59, 3, 2, 82, 89, 15, 37], ⟨269, true, (36131/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 71, 3, 10, 37, 80, 79], ⟨456, true, (132827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 77, 79, 81, 45, 44, 103], ⟨27, true, (35289/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [58, 71, 74, 11, 100, 34, 97], ⟨17, true, (95163/1000000)⟩⟩, ⟨.polynomial 29, [5, 102, 92], ⟨24, true, (72489/200000)⟩⟩, ⟨.polynomial 30, [2, 101, 92], ⟨25, true, (72489/200000)⟩⟩, ⟨.polynomial 33, [94, 6, 82], ⟨247, true, (15839/50000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (15839/50000)⟩, ⟨25, true, (72489/200000)⟩, ⟨24, true, (72489/200000)⟩, ⟨17, true, (95163/1000000)⟩, ⟨27, true, (35289/200000)⟩, ⟨456, true, (132827/1000000)⟩, ⟨269, true, (36131/200000)⟩, ⟨267, true, (6539/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, true, (15839/50000)⟩, ⟨25, true, (72489/200000)⟩, ⟨24, true, (72489/200000)⟩, ⟨17, true, (95163/1000000)⟩, ⟨27, true, (35289/200000)⟩, ⟨456, true, (132827/1000000)⟩, ⟨269, true, (36131/200000)⟩, ⟨267, true, (6539/50000)⟩, ⟨368, true, (31887/250000)⟩, ⟨568, true, (387/3125)⟩, ⟨236, true, (96417/1000000)⟩, ⟨179, true, (18679/200000)⟩, ⟨578, true, (68657/500000)⟩, ⟨367, true, (20121/200000)⟩, ⟨137, false, (476949/1000000)⟩, ⟨78, false, (624291/1000000)⟩, ⟨135, false, (687287/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨359, true, (61229/200000)⟩, ⟨78, true, (160271/500000)⟩, ⟨56, true, (160271/500000)⟩, ⟨256, true, (3387/31250)⟩, ⟨38, true, (124477/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 33, 52, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 49, [60, 6, 26], ⟨249, true, (421371/1000000)⟩⟩, ⟨.polynomial 50, [22, 59, 10], ⟨258, true, (40653/125000)⟩⟩, ⟨.polynomial 34, [9, 60, 44], ⟨278, true, (15839/50000)⟩⟩, ⟨.polynomial 35, [61, 9, 44], ⟨289, true, (73331/200000)⟩⟩, ⟨.polynomial 36, [60, 58, 9], ⟨345, true, (318827/1000000)⟩⟩, ⟨.polynomial 37, [59, 13, 14], ⟨358, true, (86097/250000)⟩⟩, ⟨.polynomial 38, [19, 14, 48], ⟨378, true, (321153/1000000)⟩⟩, ⟨.polynomial 40, [19, 50, 47], ⟨589, true, (161657/500000)⟩⟩]
def state13 : List Endpoint := [⟨589, true, (161657/500000)⟩, ⟨378, true, (321153/1000000)⟩, ⟨358, true, (86097/250000)⟩, ⟨345, true, (318827/1000000)⟩, ⟨289, true, (73331/200000)⟩, ⟨278, true, (15839/50000)⟩, ⟨258, true, (40653/125000)⟩, ⟨249, true, (421371/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [82, 75, 9, 30, 46], ⟨28, true, (125109/1000000)⟩⟩, ⟨.polynomial 2, [82, 76, 0, 78, 48], ⟨18, true, (110401/1000000)⟩⟩, ⟨.polynomial 3, [84, 4, 82, 72, 47], ⟨235, true, (126277/1000000)⟩⟩, ⟨.polynomial 4, [79, 9, 78, 70, 50], ⟨578, true, (137373/1000000)⟩⟩, ⟨.polynomial 41, [83, 61, 15, 69, 26], ⟨14, true, (20563/200000)⟩⟩, ⟨.polynomial 42, [70, 24, 65, 62, 27], ⟨149, true, (50621/500000)⟩⟩, ⟨.polynomial 6, [5, 8, 81, 76, 47], ⟨38, true, (12823/100000)⟩⟩, ⟨.polynomial 7, [82, 57, 80, 3, 30], ⟨568, true, (15481/125000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (15481/125000)⟩, ⟨38, true, (12823/100000)⟩, ⟨149, true, (50621/500000)⟩, ⟨14, true, (20563/200000)⟩, ⟨578, true, (137373/1000000)⟩, ⟨235, true, (126277/1000000)⟩, ⟨18, true, (110401/1000000)⟩, ⟨28, true, (125109/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 9, [13, 33, 56, 17, 12, 84, 51], ⟨279, true, (2387/20000)⟩⟩, ⟨.polynomial 44, [89, 77, 71, 19, 37, 81, 51], ⟨36, true, (74629/500000)⟩⟩, ⟨.polynomial 11, [72, 17, 62, 82, 36, 78, 52], ⟨369, true, (6783/50000)⟩⟩, ⟨.polynomial 45, [6, 72, 68, 91, 22, 14, 35], ⟨47, true, (115487/1000000)⟩⟩, ⟨.polynomial 13, [62, 92, 39, 74, 85, 73, 51], ⟨67, true, (135393/1000000)⟩⟩, ⟨.polynomial 46, [10, 62, 75, 17, 31, 13, 51], ⟨256, true, (1744/15625)⟩⟩, ⟨.polynomial 20, [90, 1, 67], ⟨56, true, (321393/1000000)⟩⟩, ⟨.polynomial 21, [2, 88, 65], ⟨78, true, (321393/1000000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (321393/1000000)⟩, ⟨56, true, (321393/1000000)⟩, ⟨256, true, (1744/15625)⟩, ⟨67, true, (135393/1000000)⟩, ⟨47, true, (115487/1000000)⟩, ⟨369, true, (6783/50000)⟩, ⟨36, true, (74629/500000)⟩, ⟨279, true, (2387/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [2, 82, 8], ⟨258, true, (20529/62500)⟩⟩, ⟨.polynomial 23, [84, 8, 68], ⟨259, true, (6107/20000)⟩⟩, ⟨.polynomial 27, [21], ⟨135, false, (681173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [66, 86, 95, 31, 18, 62], ⟨78, false, (1948/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [67, 87, 96, 32, 99, 91, 1], ⟨137, false, (472483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [68, 88, 97, 33, 11, 39, 83], ⟨367, true, (101043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 89, 98, 34, 97, 5], ⟨578, true, (13781/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 82, 99, 11, 97, 17, 77], ⟨179, true, (9411/100000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (9411/100000)⟩, ⟨578, true, (13781/100000)⟩, ⟨367, true, (101043/1000000)⟩, ⟨137, false, (472483/1000000)⟩, ⟨78, false, (1948/3125)⟩, ⟨135, false, (681173/1000000)⟩, ⟨259, true, (6107/20000)⟩, ⟨258, true, (20529/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 16, 97, 9, 106, 21, 94], ⟨236, true, (9653/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 2, 9, 101, 107, 22, 95], ⟨237, true, (52601/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 3, 10, 102, 71, 65], ⟨378, false, (128259/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 77, 100, 14, 102, 4], ⟨568, true, (62049/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 84, 43, 96, 98, 91, 29], ⟨368, true, (128541/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [69, 42, 91, 93, 111, 39, 38], ⟨26, true, (180071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [70, 43, 92, 94, 4, 38, 97], ⟨267, true, (131973/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [70, 3, 2, 93, 100, 13, 35], ⟨269, true, (92319/500000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (92319/500000)⟩, ⟨267, true, (131973/1000000)⟩, ⟨26, true, (180071/1000000)⟩, ⟨368, true, (128541/1000000)⟩, ⟨568, true, (62049/500000)⟩, ⟨378, false, (128259/250000)⟩, ⟨237, true, (52601/500000)⟩, ⟨236, true, (9653/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨269, true, (92319/500000)⟩, ⟨267, true, (131973/1000000)⟩, ⟨26, true, (180071/1000000)⟩, ⟨368, true, (128541/1000000)⟩, ⟨568, true, (62049/500000)⟩, ⟨378, false, (128259/250000)⟩, ⟨236, true, (9653/100000)⟩, ⟨179, true, (9411/100000)⟩, ⟨578, true, (13781/100000)⟩, ⟨367, true, (101043/1000000)⟩, ⟨137, false, (472483/1000000)⟩, ⟨78, false, (1948/3125)⟩, ⟨135, false, (681173/1000000)⟩, ⟨78, true, (321393/1000000)⟩, ⟨256, true, (1744/15625)⟩, ⟨369, true, (6783/50000)⟩, ⟨38, true, (12823/100000)⟩, ⟨18, true, (110401/1000000)⟩, ⟨345, true, (318827/1000000)⟩, ⟨25, true, (72489/200000)⟩, ⟨24, true, (72489/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 18, 21, 25, 30, 35, 41, 42, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 41, 3, 9, 18, 50, 49], ⟨456, true, (8371/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [29, 47, 49, 51, 21, 20, 73], ⟨27, true, (180071/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [28, 41, 44, 10, 70, 19, 67], ⟨17, true, (19057/200000)⟩⟩, ⟨.polynomial 29, [5, 72, 62], ⟨24, true, (366071/1000000)⟩⟩, ⟨.polynomial 30, [2, 71, 62], ⟨25, true, (366071/1000000)⟩⟩, ⟨.polynomial 33, [64, 6, 52], ⟨247, true, (317973/1000000)⟩⟩, ⟨.polynomial 50, [20, 63, 10], ⟨258, true, (164357/500000)⟩⟩, ⟨.polynomial 34, [8, 64, 48], ⟨278, true, (317973/1000000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (317973/1000000)⟩, ⟨258, true, (164357/500000)⟩, ⟨247, true, (317973/1000000)⟩, ⟨25, true, (366071/1000000)⟩, ⟨24, true, (366071/1000000)⟩, ⟨17, true, (19057/200000)⟩, ⟨27, true, (180071/1000000)⟩, ⟨456, true, (8371/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [65, 8, 48], ⟨289, true, (185319/500000)⟩⟩, ⟨.polynomial 36, [64, 62, 8], ⟨345, true, (4999/15625)⟩⟩, ⟨.polynomial 37, [63, 13, 14], ⟨358, true, (345639/1000000)⟩⟩, ⟨.polynomial 38, [20, 14, 52], ⟨378, true, (40323/125000)⟩⟩, ⟨.polynomial 39, [15, 27, 52], ⟨389, true, (357201/1000000)⟩⟩, ⟨.polynomial 40, [21, 55, 52], ⟨589, true, (32381/100000)⟩⟩, ⟨.polynomial 1, [87, 80, 9, 30, 51], ⟨28, true, (15899/125000)⟩⟩, ⟨.polynomial 2, [87, 81, 0, 83, 53], ⟨18, true, (55341/500000)⟩⟩]
def state19 : List Endpoint := [⟨18, true, (55341/500000)⟩, ⟨28, true, (15899/125000)⟩, ⟨589, true, (32381/100000)⟩, ⟨389, true, (357201/1000000)⟩, ⟨378, true, (40323/125000)⟩, ⟨358, true, (345639/1000000)⟩, ⟨345, true, (4999/15625)⟩, ⟨289, true, (185319/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 3, [89, 5, 87, 77, 52], ⟨235, true, (63241/500000)⟩⟩, ⟨.polynomial 4, [84, 10, 83, 75, 55], ⟨578, true, (34461/250000)⟩⟩, ⟨.polynomial 41, [88, 66, 15, 74, 28], ⟨14, true, (103897/1000000)⟩⟩, ⟨.polynomial 42, [75, 26, 70, 67, 29], ⟨149, true, (102841/1000000)⟩⟩, ⟨.polynomial 6, [5, 9, 86, 81, 52], ⟨38, true, (5171/40000)⟩⟩, ⟨.polynomial 7, [87, 62, 85, 3, 32], ⟨568, true, (15513/125000)⟩⟩, ⟨.polynomial 9, [14, 43, 61, 17, 13, 89, 56], ⟨279, true, (30079/250000)⟩⟩, ⟨.polynomial 43, [11, 44, 62, 94, 10, 90, 57], ⟨379, true, (31423/250000)⟩⟩]
def state20 : List Endpoint := [⟨379, true, (31423/250000)⟩, ⟨279, true, (30079/250000)⟩, ⟨568, true, (15513/125000)⟩, ⟨38, true, (5171/40000)⟩, ⟨149, true, (102841/1000000)⟩, ⟨14, true, (103897/1000000)⟩, ⟨578, true, (34461/250000)⟩, ⟨235, true, (63241/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [47, 30, 12, 83, 78, 25, 46], ⟨268, true, (2907/31250)⟩⟩, ⟨.polynomial 45, [6, 77, 73, 96, 22, 15, 37], ⟨47, true, (29221/250000)⟩⟩, ⟨.polynomial 13, [67, 97, 39, 79, 90, 78, 56], ⟨67, true, (135531/1000000)⟩⟩, ⟨.polynomial 52, [22, 30, 93, 33, 12, 80, 59], ⟨36, true, (149971/1000000)⟩⟩, ⟨.polynomial 46, [11, 68, 81, 19, 34, 14, 57], ⟨256, true, (112303/1000000)⟩⟩, ⟨.polynomial 20, [96, 2, 73], ⟨56, true, (321531/1000000)⟩⟩, ⟨.polynomial 21, [3, 94, 71], ⟨78, true, (321531/1000000)⟩⟩, ⟨.polynomial 22, [2, 6, 9], ⟨258, true, (329431/1000000)⟩⟩]
def state21 : List Endpoint := [⟨258, true, (329431/1000000)⟩, ⟨78, true, (321531/1000000)⟩, ⟨56, true, (321531/1000000)⟩, ⟨256, true, (112303/1000000)⟩, ⟨36, true, (149971/1000000)⟩, ⟨67, true, (135531/1000000)⟩, ⟨47, true, (29221/250000)⟩, ⟨268, true, (2907/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [90, 9, 74], ⟨259, true, (76579/250000)⟩⟩, ⟨.polynomial 24, [8, 33, 73], ⟨289, true, (185331/500000)⟩⟩, ⟨.polynomial 47, [86, 10, 76], ⟨359, true, (77923/250000)⟩⟩, ⟨.polynomial 27, [25], ⟨135, false, (10626/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [74, 94, 103, 34, 21, 70], ⟨78, false, (623079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [75, 95, 104, 35, 107, 99, 1], ⟨137, false, (471673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [76, 96, 105, 36, 10, 44, 91], ⟨367, true, (50577/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 97, 106, 37, 105, 7], ⟨578, true, (6897/50000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (6897/50000)⟩, ⟨367, true, (50577/500000)⟩, ⟨137, false, (471673/1000000)⟩, ⟨78, false, (623079/1000000)⟩, ⟨135, false, (10626/15625)⟩, ⟨359, true, (77923/250000)⟩, ⟨289, true, (185331/500000)⟩, ⟨259, true, (76579/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨578, true, (6897/50000)⟩, ⟨367, true, (50577/500000)⟩, ⟨137, false, (471673/1000000)⟩, ⟨78, false, (623079/1000000)⟩, ⟨135, false, (10626/15625)⟩, ⟨359, true, (77923/250000)⟩, ⟨289, true, (185331/500000)⟩, ⟨259, true, (76579/250000)⟩, ⟨78, true, (321531/1000000)⟩, ⟨56, true, (321531/1000000)⟩, ⟨256, true, (112303/1000000)⟩, ⟨67, true, (135531/1000000)⟩, ⟨47, true, (29221/250000)⟩, ⟨268, true, (2907/31250)⟩, ⟨568, true, (15513/125000)⟩, ⟨38, true, (5171/40000)⟩, ⟨149, true, (102841/1000000)⟩, ⟨235, true, (63241/500000)⟩, ⟨18, true, (55341/500000)⟩, ⟨378, true, (40323/125000)⟩, ⟨345, true, (4999/15625)⟩, ⟨247, true, (317973/1000000)⟩, ⟨25, true, (366071/1000000)⟩, ⟨24, true, (366071/1000000)⟩, ⟨456, true, (8371/62500)⟩, ⟨267, true, (131973/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 19, 20, 23, 24, 28, 30, 34, 35, 36, 39, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [40, 55, 71, 12, 69, 16, 50], ⟨179, true, (47163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [40, 15, 69, 10, 78, 18, 66], ⟨236, true, (12069/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 2, 10, 73, 79, 19, 67], ⟨237, true, (52641/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [42, 3, 11, 74, 44, 38], ⟨378, false, (102607/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 50, 72, 15, 74, 4], ⟨568, true, (62087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [34, 57, 30, 68, 70, 64, 24], ⟨368, true, (32191/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [42, 30, 64, 66, 83, 29, 28], ⟨26, true, (181243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [43, 31, 65, 67, 4, 28, 69], ⟨267, true, (8263/62500)⟩⟩]
def state23 : List Endpoint := [⟨267, true, (8263/62500)⟩, ⟨26, true, (181243/1000000)⟩, ⟨368, true, (32191/250000)⟩, ⟨568, true, (62087/500000)⟩, ⟨378, false, (102607/200000)⟩, ⟨237, true, (52641/500000)⟩, ⟨236, true, (12069/125000)⟩, ⟨179, true, (47163/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [43, 3, 2, 66, 72, 15, 14], ⟨269, true, (11599/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 55, 3, 10, 29, 64, 63], ⟨456, true, (134137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 61, 63, 65, 33, 32, 86], ⟨27, true, (181243/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 55, 58, 11, 83, 29, 80], ⟨17, true, (47661/500000)⟩⟩, ⟨.polynomial 29, [5, 85, 75], ⟨24, true, (367243/1000000)⟩⟩, ⟨.polynomial 30, [2, 84, 75], ⟨25, true, (367243/1000000)⟩⟩, ⟨.polynomial 33, [77, 6, 66], ⟨247, true, (4972/15625)⟩⟩, ⟨.polynomial 49, [78, 6, 45], ⟨249, true, (4263/10000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (4263/10000)⟩, ⟨247, true, (4972/15625)⟩, ⟨25, true, (367243/1000000)⟩, ⟨24, true, (367243/1000000)⟩, ⟨17, true, (47661/500000)⟩, ⟨27, true, (181243/1000000)⟩, ⟨456, true, (134137/1000000)⟩, ⟨269, true, (11599/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [26, 29, 11], ⟨258, true, (329501/1000000)⟩⟩, ⟨.polynomial 34, [9, 30, 63], ⟨278, true, (39779/125000)⟩⟩, ⟨.polynomial 35, [31, 9, 63], ⟨289, true, (46451/125000)⟩⟩, ⟨.polynomial 36, [79, 77, 9], ⟨345, true, (320137/1000000)⟩⟩, ⟨.polynomial 37, [78, 14, 15], ⟨358, true, (172969/500000)⟩⟩, ⟨.polynomial 38, [22, 15, 67], ⟨378, true, (161459/500000)⟩⟩, ⟨.polynomial 40, [22, 69, 66], ⟨589, true, (16197/50000)⟩⟩, ⟨.polynomial 1, [100, 93, 9, 38, 65], ⟨28, true, (127801/1000000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (127801/1000000)⟩, ⟨589, true, (16197/50000)⟩, ⟨378, true, (161459/500000)⟩, ⟨358, true, (172969/500000)⟩, ⟨345, true, (320137/1000000)⟩, ⟨289, true, (46451/125000)⟩, ⟨278, true, (39779/125000)⟩, ⟨258, true, (329501/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [100, 94, 0, 96, 67], ⟨18, true, (27691/250000)⟩⟩, ⟨.polynomial 3, [102, 4, 100, 90, 66], ⟨235, true, (126531/1000000)⟩⟩, ⟨.polynomial 4, [97, 9, 96, 88, 69], ⟨578, true, (2759/20000)⟩⟩, ⟨.polynomial 41, [101, 80, 15, 88, 29], ⟨14, true, (26027/250000)⟩⟩, ⟨.polynomial 42, [89, 27, 84, 81, 30], ⟨149, true, (25803/250000)⟩⟩, ⟨.polynomial 6, [5, 8, 99, 94, 66], ⟨38, true, (129571/1000000)⟩⟩, ⟨.polynomial 7, [100, 76, 98, 3, 33], ⟨568, true, (4967/40000)⟩⟩, ⟨.polynomial 9, [13, 57, 75, 17, 12, 102, 70], ⟨279, true, (120577/1000000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (120577/1000000)⟩, ⟨568, true, (4967/40000)⟩, ⟨38, true, (129571/1000000)⟩, ⟨149, true, (25803/250000)⟩, ⟨14, true, (26027/250000)⟩, ⟨578, true, (2759/20000)⟩, ⟨235, true, (126531/1000000)⟩, ⟨18, true, (27691/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [90, 16, 80, 99, 37, 95, 70], ⟨369, true, (8567/62500)⟩⟩, ⟨.polynomial 51, [61, 31, 11, 96, 92, 25, 60], ⟨268, true, (291/3125)⟩⟩, ⟨.polynomial 45, [6, 91, 87, 109, 22, 14, 38], ⟨47, true, (117149/1000000)⟩⟩, ⟨.polynomial 13, [81, 110, 43, 93, 103, 92, 70], ⟨67, true, (135553/1000000)⟩⟩, ⟨.polynomial 52, [22, 30, 106, 34, 12, 94, 73], ⟨36, true, (75167/500000)⟩⟩, ⟨.polynomial 46, [11, 82, 95, 18, 35, 14, 71], ⟨256, true, (112469/1000000)⟩⟩, ⟨.polynomial 20, [109, 2, 87], ⟨56, true, (321553/1000000)⟩⟩, ⟨.polynomial 21, [3, 107, 85], ⟨78, true, (321553/1000000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (321553/1000000)⟩, ⟨56, true, (321553/1000000)⟩, ⟨256, true, (112469/1000000)⟩, ⟨36, true, (75167/500000)⟩, ⟨67, true, (135553/1000000)⟩, ⟨47, true, (117149/1000000)⟩, ⟨268, true, (291/3125)⟩, ⟨369, true, (8567/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨78, true, (321553/1000000)⟩, ⟨56, true, (321553/1000000)⟩, ⟨256, true, (112469/1000000)⟩, ⟨36, true, (75167/500000)⟩, ⟨67, true, (135553/1000000)⟩, ⟨47, true, (117149/1000000)⟩, ⟨268, true, (291/3125)⟩, ⟨369, true, (8567/62500)⟩, ⟨279, true, (120577/1000000)⟩, ⟨568, true, (4967/40000)⟩, ⟨38, true, (129571/1000000)⟩, ⟨149, true, (25803/250000)⟩, ⟨235, true, (126531/1000000)⟩, ⟨18, true, (27691/250000)⟩, ⟨28, true, (127801/1000000)⟩, ⟨378, true, (161459/500000)⟩, ⟨345, true, (320137/1000000)⟩, ⟨247, true, (4972/15625)⟩, ⟨25, true, (367243/1000000)⟩, ⟨24, true, (367243/1000000)⟩, ⟨27, true, (181243/1000000)⟩, ⟨456, true, (134137/1000000)⟩, ⟨269, true, (11599/62500)⟩, ⟨267, true, (8263/62500)⟩, ⟨378, false, (102607/200000)⟩, ⟨236, true, (12069/125000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 20, 25, 26, 27, 29, 30, 31, 32, 36, 38, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [2, 6, 9], ⟨258, true, (82441/250000)⟩⟩, ⟨.polynomial 23, [63, 9, 48], ⟨259, true, (306577/1000000)⟩⟩, ⟨.polynomial 24, [8, 24, 47], ⟨289, true, (46463/125000)⟩⟩, ⟨.polynomial 27, [19], ⟨135, false, (679863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [47, 66, 75, 24, 18, 43], ⟨78, false, (622997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [48, 67, 76, 25, 79, 71, 1], ⟨137, false, (471527/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [49, 68, 77, 26, 9, 31, 64], ⟨367, true, (50603/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [50, 69, 78, 27, 77, 6], ⟨578, true, (27597/200000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (27597/200000)⟩, ⟨367, true, (50603/500000)⟩, ⟨137, false, (471527/1000000)⟩, ⟨78, false, (622997/1000000)⟩, ⟨135, false, (679863/1000000)⟩, ⟨289, true, (46463/125000)⟩, ⟨259, true, (306577/1000000)⟩, ⟨258, true, (82441/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [48, 63, 79, 13, 77, 19, 58], ⟨179, true, (11797/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [48, 18, 77, 10, 86, 21, 74], ⟨236, true, (96557/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [49, 2, 10, 81, 87, 22, 75], ⟨237, true, (105301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 57, 79, 15, 81, 3], ⟨568, true, (124197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [41, 64, 35, 75, 77, 71, 27], ⟨368, true, (8051/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [49, 34, 71, 73, 90, 32, 31], ⟨26, true, (181621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [50, 35, 72, 74, 3, 31, 76], ⟨267, true, (66127/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [50, 3, 2, 73, 79, 13, 12], ⟨269, true, (18583/100000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (18583/100000)⟩, ⟨267, true, (66127/500000)⟩, ⟨26, true, (181621/1000000)⟩, ⟨368, true, (8051/62500)⟩, ⟨568, true, (124197/1000000)⟩, ⟨237, true, (105301/1000000)⟩, ⟨236, true, (96557/1000000)⟩, ⟨179, true, (11797/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [40, 62, 3, 9, 32, 71, 70], ⟨456, true, (67087/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 68, 70, 72, 36, 35, 93], ⟨27, true, (181621/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [49, 62, 65, 10, 90, 31, 87], ⟨17, true, (95333/1000000)⟩⟩, ⟨.polynomial 29, [5, 92, 82], ⟨24, true, (367621/1000000)⟩⟩, ⟨.polynomial 30, [2, 91, 82], ⟨25, true, (367621/1000000)⟩⟩, ⟨.polynomial 33, [84, 6, 73], ⟨247, true, (159127/500000)⟩⟩, ⟨.polynomial 34, [7, 28, 68], ⟨278, true, (159187/500000)⟩⟩, ⟨.polynomial 35, [29, 7, 68], ⟨289, true, (7439/20000)⟩⟩]
def state30 : List Endpoint := [⟨289, true, (7439/20000)⟩, ⟨278, true, (159187/500000)⟩, ⟨247, true, (159127/500000)⟩, ⟨25, true, (367621/1000000)⟩, ⟨24, true, (367621/1000000)⟩, ⟨17, true, (95333/1000000)⟩, ⟨27, true, (181621/1000000)⟩, ⟨456, true, (67087/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [84, 82, 7], ⟨345, true, (160087/500000)⟩⟩, ⟨.polynomial 37, [83, 12, 13], ⟨358, true, (346013/1000000)⟩⟩, ⟨.polynomial 38, [19, 13, 72], ⟨378, true, (161511/500000)⟩⟩, ⟨.polynomial 39, [14, 34, 72], ⟨389, true, (44861/125000)⟩⟩, ⟨.polynomial 40, [20, 75, 72], ⟨589, true, (64797/200000)⟩⟩, ⟨.polynomial 1, [106, 99, 8, 39, 71], ⟨28, true, (127981/1000000)⟩⟩, ⟨.polynomial 2, [106, 100, 0, 102, 73], ⟨18, true, (27697/250000)⟩⟩, ⟨.polynomial 3, [108, 5, 106, 96, 72], ⟨235, true, (7909/62500)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (7909/62500)⟩, ⟨18, true, (27697/250000)⟩, ⟨28, true, (127981/1000000)⟩, ⟨589, true, (64797/200000)⟩, ⟨389, true, (44861/125000)⟩, ⟨378, true, (161511/500000)⟩, ⟨358, true, (346013/1000000)⟩, ⟨345, true, (160087/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨235, true, (7909/62500)⟩, ⟨18, true, (27697/250000)⟩, ⟨28, true, (127981/1000000)⟩, ⟨589, true, (64797/200000)⟩, ⟨389, true, (44861/125000)⟩, ⟨378, true, (161511/500000)⟩, ⟨358, true, (346013/1000000)⟩, ⟨345, true, (160087/500000)⟩, ⟨289, true, (7439/20000)⟩, ⟨278, true, (159187/500000)⟩, ⟨247, true, (159127/500000)⟩, ⟨25, true, (367621/1000000)⟩, ⟨24, true, (367621/1000000)⟩, ⟨17, true, (95333/1000000)⟩, ⟨27, true, (181621/1000000)⟩, ⟨456, true, (67087/500000)⟩, ⟨269, true, (18583/100000)⟩, ⟨267, true, (66127/500000)⟩, ⟨368, true, (8051/62500)⟩, ⟨568, true, (124197/1000000)⟩, ⟨236, true, (96557/1000000)⟩, ⟨179, true, (11797/125000)⟩, ⟨137, false, (471527/1000000)⟩, ⟨135, false, (679863/1000000)⟩, ⟨78, true, (321553/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 26, 28, 32, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 41, [73, 52, 13, 60, 22], ⟨14, true, (104151/1000000)⟩⟩, ⟨.polynomial 42, [61, 22, 56, 53, 23], ⟨149, true, (103289/1000000)⟩⟩, ⟨.polynomial 6, [4, 8, 71, 66, 38], ⟨38, true, (129657/1000000)⟩⟩, ⟨.polynomial 9, [12, 28, 46, 14, 11, 73, 41], ⟨279, true, (3771/31250)⟩⟩, ⟨.polynomial 43, [9, 29, 47, 78, 8, 74, 42], ⟨379, true, (125929/1000000)⟩⟩, ⟨.polynomial 51, [32, 25, 10, 67, 63, 22, 31], ⟨268, true, (18629/200000)⟩⟩, ⟨.polynomial 45, [5, 62, 58, 80, 19, 13, 29], ⟨47, true, (293/2500)⟩⟩, ⟨.polynomial 13, [52, 81, 31, 64, 74, 63, 41], ⟨67, true, (135557/1000000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (135557/1000000)⟩, ⟨47, true, (293/2500)⟩, ⟨268, true, (18629/200000)⟩, ⟨379, true, (125929/1000000)⟩, ⟨279, true, (3771/31250)⟩, ⟨38, true, (129657/1000000)⟩, ⟨149, true, (103289/1000000)⟩, ⟨14, true, (104151/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [19, 26, 77, 28, 10, 65, 44], ⟨36, true, (150439/1000000)⟩⟩, ⟨.polynomial 46, [9, 53, 66, 17, 29, 12, 42], ⟨256, true, (56263/500000)⟩⟩, ⟨.polynomial 20, [80, 2, 58], ⟨56, true, (321557/1000000)⟩⟩, ⟨.polynomial 21, [3, 78, 56], ⟨78, true, (321557/1000000)⟩⟩, ⟨.polynomial 22, [2, 6, 31], ⟨258, true, (82467/250000)⟩⟩, ⟨.polynomial 23, [74, 9, 59], ⟨259, true, (19167/62500)⟩⟩, ⟨.polynomial 24, [8, 30, 58], ⟨289, true, (14879/40000)⟩⟩, ⟨.polynomial 47, [71, 10, 61], ⟨359, true, (311929/1000000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (311929/1000000)⟩, ⟨289, true, (14879/40000)⟩, ⟨259, true, (19167/62500)⟩, ⟨258, true, (82467/250000)⟩, ⟨78, true, (321557/1000000)⟩, ⟨56, true, (321557/1000000)⟩, ⟨256, true, (56263/500000)⟩, ⟨36, true, (150439/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [23], ⟨135, false, (339913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [59, 78, 87, 31, 19, 55], ⟨78, false, (622973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [60, 79, 88, 32, 91, 83, 1], ⟨137, false, (471499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [61, 80, 89, 33, 10, 39, 76], ⟨367, true, (101221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 81, 90, 34, 89, 7], ⟨578, true, (137999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [60, 75, 91, 14, 89, 19, 70], ⟨179, true, (47193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 41, 89, 11, 98, 22, 86], ⟨236, true, (96559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 2, 11, 93, 99, 23, 87], ⟨237, true, (52653/500000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (52653/500000)⟩, ⟨236, true, (96559/1000000)⟩, ⟨179, true, (47193/500000)⟩, ⟨578, true, (137999/1000000)⟩, ⟨367, true, (101221/1000000)⟩, ⟨137, false, (471499/1000000)⟩, ⟨78, false, (622973/1000000)⟩, ⟨135, false, (339913/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [62, 3, 12, 94, 64, 58], ⟨378, false, (256517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 70, 92, 17, 94, 4], ⟨568, true, (31051/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 77, 43, 88, 90, 84, 31], ⟨368, true, (2013/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [62, 42, 84, 86, 103, 39, 38], ⟨26, true, (11359/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 43, 85, 87, 4, 38, 89], ⟨267, true, (16533/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [63, 3, 2, 86, 92, 15, 14], ⟨269, true, (185901/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 75, 3, 10, 37, 84, 83], ⟨456, true, (6709/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 81, 83, 85, 43, 42, 106], ⟨27, true, (11359/62500)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (11359/62500)⟩, ⟨456, true, (6709/50000)⟩, ⟨269, true, (185901/1000000)⟩, ⟨267, true, (16533/125000)⟩, ⟨26, true, (11359/62500)⟩, ⟨368, true, (2013/15625)⟩, ⟨568, true, (31051/250000)⟩, ⟨378, false, (256517/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨27, true, (11359/62500)⟩, ⟨456, true, (6709/50000)⟩, ⟨269, true, (185901/1000000)⟩, ⟨267, true, (16533/125000)⟩, ⟨26, true, (11359/62500)⟩, ⟨368, true, (2013/15625)⟩, ⟨568, true, (31051/250000)⟩, ⟨378, false, (256517/500000)⟩, ⟨236, true, (96559/1000000)⟩, ⟨179, true, (47193/500000)⟩, ⟨578, true, (137999/1000000)⟩, ⟨367, true, (101221/1000000)⟩, ⟨137, false, (471499/1000000)⟩, ⟨135, false, (339913/500000)⟩, ⟨359, true, (311929/1000000)⟩, ⟨78, true, (321557/1000000)⟩, ⟨67, true, (135557/1000000)⟩, ⟨268, true, (18629/200000)⟩, ⟨38, true, (129657/1000000)⟩, ⟨18, true, (27697/250000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 20, 24, 26, 29, 33, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [25, 38, 41, 10, 65, 19, 62], ⟨17, true, (11917/125000)⟩⟩, ⟨.polynomial 29, [5, 67, 57], ⟨24, true, (5746/15625)⟩⟩, ⟨.polynomial 30, [2, 66, 57], ⟨25, true, (5746/15625)⟩⟩, ⟨.polynomial 33, [59, 6, 48], ⟨247, true, (39783/125000)⟩⟩, ⟨.polynomial 49, [60, 6, 28], ⟨249, true, (426617/1000000)⟩⟩, ⟨.polynomial 34, [8, 22, 45], ⟨278, true, (318409/1000000)⟩⟩, ⟨.polynomial 35, [23, 8, 45], ⟨289, true, (186023/500000)⟩⟩, ⟨.polynomial 36, [60, 58, 8], ⟨345, true, (16009/50000)⟩⟩]
def state36 : List Endpoint := [⟨345, true, (16009/50000)⟩, ⟨289, true, (186023/500000)⟩, ⟨278, true, (318409/1000000)⟩, ⟨249, true, (426617/1000000)⟩, ⟨247, true, (39783/125000)⟩, ⟨25, true, (5746/15625)⟩, ⟨24, true, (5746/15625)⟩, ⟨17, true, (11917/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [59, 13, 14], ⟨358, true, (86509/250000)⟩⟩, ⟨.polynomial 38, [20, 14, 49], ⟨378, true, (323053/1000000)⟩⟩, ⟨.polynomial 40, [20, 51, 48], ⟨589, true, (323999/1000000)⟩⟩, ⟨.polynomial 1, [81, 74, 8, 29, 47], ⟨28, true, (25607/200000)⟩⟩, ⟨.polynomial 2, [81, 75, 0, 77, 49], ⟨18, true, (27699/250000)⟩⟩, ⟨.polynomial 3, [83, 4, 81, 71, 48], ⟨235, true, (126547/1000000)⟩⟩, ⟨.polynomial 41, [81, 60, 13, 68, 26], ⟨14, true, (104159/1000000)⟩⟩, ⟨.polynomial 42, [69, 24, 64, 61, 27], ⟨149, true, (12913/125000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (12913/125000)⟩, ⟨14, true, (104159/1000000)⟩, ⟨235, true, (126547/1000000)⟩, ⟨18, true, (27699/250000)⟩, ⟨28, true, (25607/200000)⟩, ⟨589, true, (323999/1000000)⟩, ⟨378, true, (323053/1000000)⟩, ⟨358, true, (86509/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [4, 7, 79, 74, 47], ⟨38, true, (64841/500000)⟩⟩, ⟨.polynomial 9, [11, 37, 55, 14, 10, 81, 50], ⟨279, true, (1207/10000)⟩⟩, ⟨.polynomial 11, [69, 13, 60, 78, 32, 74, 50], ⟨369, true, (137147/1000000)⟩⟩, ⟨.polynomial 51, [41, 27, 9, 75, 71, 22, 40], ⟨268, true, (2911/31250)⟩⟩, ⟨.polynomial 45, [5, 70, 66, 88, 19, 12, 33], ⟨47, true, (117209/1000000)⟩⟩, ⟨.polynomial 52, [18, 26, 84, 29, 9, 72, 52], ⟨36, true, (18809/125000)⟩⟩, ⟨.polynomial 46, [8, 61, 73, 15, 30, 11, 50], ⟨256, true, (56271/500000)⟩⟩, ⟨.polynomial 22, [0, 3, 29], ⟨258, true, (164949/500000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (164949/500000)⟩, ⟨256, true, (56271/500000)⟩, ⟨36, true, (18809/125000)⟩, ⟨47, true, (117209/1000000)⟩, ⟨268, true, (2911/31250)⟩, ⟨369, true, (137147/1000000)⟩, ⟨279, true, (1207/10000)⟩, ⟨38, true, (64841/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 23, [79, 6, 65], ⟨259, true, (3067/10000)⟩⟩, ⟨.polynomial 24, [5, 27, 64], ⟨289, true, (372053/1000000)⟩⟩, ⟨.polynomial 27, [18], ⟨135, false, (33991/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [64, 82, 91, 27, 15, 60], ⟨78, false, (124593/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [65, 83, 92, 28, 95, 87, 1], ⟨137, false, (94299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [66, 84, 93, 29, 7, 37, 80], ⟨367, true, (4049/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [67, 85, 94, 30, 93, 6], ⟨578, true, (138003/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 79, 95, 10, 93, 15, 74], ⟨179, true, (23597/250000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (23597/250000)⟩, ⟨578, true, (138003/1000000)⟩, ⟨367, true, (4049/40000)⟩, ⟨137, false, (94299/200000)⟩, ⟨78, false, (124593/200000)⟩, ⟨135, false, (33991/50000)⟩, ⟨289, true, (372053/1000000)⟩, ⟨259, true, (3067/10000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 1, 47, 96, 102, 18, 90], ⟨237, true, (105307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [5, 73, 94, 49, 96, 2], ⟨568, true, (62103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [57, 79, 37, 90, 92, 86, 24], ⟨368, true, (128837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [65, 36, 86, 88, 105, 33, 32], ⟨26, true, (181783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [66, 37, 87, 89, 3, 32, 91], ⟨267, true, (66133/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [66, 3, 2, 88, 94, 12, 11], ⟨269, true, (92961/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [45, 78, 3, 8, 30, 86, 85], ⟨456, true, (134181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [66, 83, 85, 87, 37, 36, 108], ⟨27, true, (181783/1000000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (181783/1000000)⟩, ⟨456, true, (134181/1000000)⟩, ⟨269, true, (92961/500000)⟩, ⟨267, true, (66133/500000)⟩, ⟨26, true, (181783/1000000)⟩, ⟨368, true, (128837/1000000)⟩, ⟨568, true, (62103/500000)⟩, ⟨237, true, (105307/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨27, true, (181783/1000000)⟩, ⟨456, true, (134181/1000000)⟩, ⟨269, true, (92961/500000)⟩, ⟨267, true, (66133/500000)⟩, ⟨26, true, (181783/1000000)⟩, ⟨368, true, (128837/1000000)⟩, ⟨568, true, (62103/500000)⟩, ⟨179, true, (23597/250000)⟩, ⟨578, true, (138003/1000000)⟩, ⟨367, true, (4049/40000)⟩, ⟨137, false, (94299/200000)⟩, ⟨135, false, (33991/50000)⟩, ⟨268, true, (2911/31250)⟩, ⟨369, true, (137147/1000000)⟩, ⟨38, true, (64841/500000)⟩, ⟨18, true, (27699/250000)⟩, ⟨236, true, (96559/1000000)⟩, ⟨67, true, (135557/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 20, 21, 23, 27, 48, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [23, 36, 39, 8, 61, 15, 58], ⟨17, true, (95337/1000000)⟩⟩, ⟨.polynomial 29, [5, 63, 54], ⟨24, true, (367783/1000000)⟩⟩, ⟨.polynomial 30, [2, 62, 54], ⟨25, true, (367783/1000000)⟩⟩, ⟨.polynomial 34, [6, 15, 41], ⟨278, true, (159209/500000)⟩⟩, ⟨.polynomial 35, [16, 6, 41], ⟨289, true, (186037/500000)⟩⟩, ⟨.polynomial 36, [55, 53, 6], ⟨345, true, (320181/1000000)⟩⟩, ⟨.polynomial 37, [54, 11, 12], ⟨358, true, (346043/1000000)⟩⟩, ⟨.polynomial 38, [16, 12, 45], ⟨378, true, (161531/500000)⟩⟩]
def state41 : List Endpoint := [⟨378, true, (161531/500000)⟩, ⟨358, true, (346043/1000000)⟩, ⟨345, true, (320181/1000000)⟩, ⟨289, true, (186037/500000)⟩, ⟨278, true, (159209/500000)⟩, ⟨25, true, (367783/1000000)⟩, ⟨24, true, (367783/1000000)⟩, ⟨17, true, (95337/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [13, 21, 45], ⟨389, true, (44873/125000)⟩⟩, ⟨.polynomial 40, [17, 48, 45], ⟨589, true, (324003/1000000)⟩⟩, ⟨.polynomial 1, [76, 69, 7, 24, 44], ⟨28, true, (32013/250000)⟩⟩, ⟨.polynomial 3, [77, 4, 75, 66, 44], ⟨235, true, (31637/250000)⟩⟩, ⟨.polynomial 41, [75, 56, 11, 63, 22], ⟨14, true, (104161/1000000)⟩⟩, ⟨.polynomial 42, [64, 20, 59, 57, 23], ⟨149, true, (103307/1000000)⟩⟩, ⟨.polynomial 6, [3, 7, 73, 69, 43], ⟨38, true, (129691/1000000)⟩⟩, ⟨.polynomial 9, [11, 33, 51, 12, 10, 75, 46], ⟨279, true, (120709/1000000)⟩⟩]
def state42 : List Endpoint := [⟨279, true, (120709/1000000)⟩, ⟨38, true, (129691/1000000)⟩, ⟨149, true, (103307/1000000)⟩, ⟨14, true, (104161/1000000)⟩, ⟨235, true, (31637/250000)⟩, ⟨28, true, (32013/250000)⟩, ⟨589, true, (324003/1000000)⟩, ⟨389, true, (44873/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [8, 34, 52, 80, 7, 76, 47], ⟨379, true, (25189/200000)⟩⟩, ⟨.polynomial 51, [37, 33, 9, 70, 66, 20, 36], ⟨268, true, (93153/1000000)⟩⟩, ⟨.polynomial 45, [5, 65, 62, 82, 17, 12, 29], ⟨47, true, (117211/1000000)⟩⟩, ⟨.polynomial 52, [16, 24, 78, 35, 8, 67, 48], ⟨36, true, (150483/1000000)⟩⟩, ⟨.polynomial 46, [8, 57, 68, 15, 36, 10, 46], ⟨256, true, (56273/500000)⟩⟩, ⟨.polynomial 22, [0, 3, 27], ⟨258, true, (65981/200000)⟩⟩, ⟨.polynomial 23, [74, 6, 61], ⟨259, true, (306709/1000000)⟩⟩, ⟨.polynomial 53, [26, 5, 61], ⟨278, true, (318419/1000000)⟩⟩]
def state43 : List Endpoint := [⟨278, true, (318419/1000000)⟩, ⟨259, true, (306709/1000000)⟩, ⟨258, true, (65981/200000)⟩, ⟨256, true, (56273/500000)⟩, ⟨36, true, (150483/1000000)⟩, ⟨47, true, (117211/1000000)⟩, ⟨268, true, (93153/1000000)⟩, ⟨379, true, (25189/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 24, [6, 26, 61], ⟨289, true, (14883/40000)⟩⟩, ⟨.polynomial 47, [72, 8, 64], ⟨359, true, (62389/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [61, 78, 86, 26, 15, 57], ⟨78, false, (622963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [62, 79, 87, 27, 7, 43, 75], ⟨367, true, (101227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 88, 28, 87, 6], ⟨578, true, (34501/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 74, 89, 10, 87, 15, 70], ⟨179, true, (94389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 68, 87, 47, 89, 1], ⟨568, true, (124207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 74, 34, 84, 86, 80, 23], ⟨368, true, (64419/500000)⟩⟩]
def state44 : List Endpoint := [⟨368, true, (64419/500000)⟩, ⟨568, true, (124207/1000000)⟩, ⟨179, true, (94389/1000000)⟩, ⟨578, true, (34501/250000)⟩, ⟨367, true, (101227/1000000)⟩, ⟨78, false, (622963/1000000)⟩, ⟨359, true, (62389/200000)⟩, ⟨289, true, (14883/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨368, true, (64419/500000)⟩, ⟨568, true, (124207/1000000)⟩, ⟨179, true, (94389/1000000)⟩, ⟨578, true, (34501/250000)⟩, ⟨367, true, (101227/1000000)⟩, ⟨359, true, (62389/200000)⟩, ⟨289, true, (14883/40000)⟩, ⟨278, true, (318419/1000000)⟩, ⟨259, true, (306709/1000000)⟩, ⟨268, true, (93153/1000000)⟩, ⟨38, true, (129691/1000000)⟩, ⟨25, true, (367783/1000000)⟩, ⟨24, true, (367783/1000000)⟩, ⟨456, true, (134181/1000000)⟩, ⟨267, true, (66133/500000)⟩, ⟨236, true, (96559/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 17, 29, 30, 33, 35, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [25, 13, 42, 44, 57, 12, 11], ⟨26, true, (45449/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [25, 2, 1, 43, 48, 9, 7], ⟨269, true, (23241/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [24, 39, 41, 42, 14, 13, 58], ⟨27, true, (45449/250000)⟩⟩, ⟨.polynomial 29, [2, 57, 49], ⟨24, true, (91949/250000)⟩⟩, ⟨.polynomial 30, [1, 56, 49], ⟨25, true, (91949/250000)⟩⟩, ⟨.polynomial 49, [51, 3, 25], ⟨249, true, (106661/250000)⟩⟩, ⟨.polynomial 35, [15, 4, 39], ⟨289, true, (372081/1000000)⟩⟩, ⟨.polynomial 37, [49, 7, 8], ⟨358, true, (69209/200000)⟩⟩]
def state45 : List Endpoint := [⟨358, true, (69209/200000)⟩, ⟨289, true, (372081/1000000)⟩, ⟨249, true, (106661/250000)⟩, ⟨25, true, (91949/250000)⟩, ⟨24, true, (91949/250000)⟩, ⟨27, true, (45449/250000)⟩, ⟨269, true, (23241/125000)⟩, ⟨26, true, (45449/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [12, 8, 42], ⟨378, true, (64613/200000)⟩⟩, ⟨.polynomial 40, [12, 44, 41], ⟨589, true, (81001/250000)⟩⟩, ⟨.polynomial 1, [67, 61, 5, 20, 40], ⟨28, true, (128057/1000000)⟩⟩, ⟨.polynomial 3, [68, 3, 66, 59, 40], ⟨235, true, (126549/1000000)⟩⟩, ⟨.polynomial 6, [1, 4, 63, 60, 38], ⟨38, true, (129693/1000000)⟩⟩, ⟨.polynomial 9, [20, 29, 45, 8, 6, 65, 41], ⟨279, true, (120711/1000000)⟩⟩, ⟨.polynomial 11, [56, 8, 50, 63, 19, 60, 41], ⟨369, true, (137153/1000000)⟩⟩, ⟨.polynomial 51, [33, 30, 6, 61, 58, 29, 32], ⟨268, true, (46577/500000)⟩⟩]
def state46 : List Endpoint := [⟨268, true, (46577/500000)⟩, ⟨369, true, (137153/1000000)⟩, ⟨279, true, (120711/1000000)⟩, ⟨38, true, (129693/1000000)⟩, ⟨235, true, (126549/1000000)⟩, ⟨28, true, (128057/1000000)⟩, ⟨589, true, (81001/250000)⟩, ⟨378, true, (64613/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨268, true, (46577/500000)⟩, ⟨369, true, (137153/1000000)⟩, ⟨279, true, (120711/1000000)⟩, ⟨38, true, (129693/1000000)⟩, ⟨235, true, (126549/1000000)⟩, ⟨589, true, (81001/250000)⟩, ⟨378, true, (64613/200000)⟩, ⟨25, true, (91949/250000)⟩, ⟨24, true, (91949/250000)⟩, ⟨269, true, (23241/125000)⟩, ⟨568, true, (124207/1000000)⟩, ⟨179, true, (94389/1000000)⟩, ⟨267, true, (66133/500000)⟩, ⟨236, true, (96559/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 11, 12, 14, 17, 18, 30, 31, 35, 37, 38, 39, 40, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 72, 73] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 23, [31, 2, 23], ⟨259, true, (306711/1000000)⟩⟩, ⟨.polynomial 24, [1, 10, 23], ⟨289, true, (186041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [16, 27, 14, 34, 36, 32, 8], ⟨368, true, (128839/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [21, 13, 0, 32, 36, 2, 1], ⟨269, true, (18593/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [20, 28, 30, 31, 12, 11, 43], ⟨27, true, (909/5000)⟩⟩, ⟨.polynomial 30, [0, 42, 36], ⟨25, true, (1839/5000)⟩⟩, ⟨.polynomial 35, [6, 2, 28], ⟨289, true, (93021/250000)⟩⟩, ⟨.polynomial 37, [36, 4, 17], ⟨358, true, (173023/500000)⟩⟩]
def state47 : List Endpoint := [⟨358, true, (173023/500000)⟩, ⟨289, true, (93021/250000)⟩, ⟨25, true, (1839/5000)⟩, ⟨27, true, (909/5000)⟩, ⟨269, true, (18593/100000)⟩, ⟨368, true, (128839/1000000)⟩, ⟨289, true, (186041/500000)⟩, ⟨259, true, (306711/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [48, 44, 2, 11, 27], ⟨28, true, (128059/1000000)⟩⟩, ⟨.polynomial 2, [48, 45, 0, 47, 29], ⟨18, true, (110799/1000000)⟩⟩, ⟨.polynomial 54, [48, 31, 0, 33, 46, 21, 25], ⟨79, true, (100627/1000000)⟩⟩, ⟨.polynomial 46, [15, 33, 40, 4, 24, 16, 28], ⟨256, true, (28137/250000)⟩⟩, ⟨.polynomial 22, [0, 12, 22], ⟨258, true, (329909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [33, 44, 50, 8, 49, 0], ⟨578, true, (27601/200000)⟩⟩]
def state48 : List Endpoint := [⟨578, true, (27601/200000)⟩, ⟨258, true, (329909/1000000)⟩, ⟨256, true, (28137/250000)⟩, ⟨79, true, (100627/1000000)⟩, ⟨18, true, (110799/1000000)⟩, ⟨28, true, (128059/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-173023/500000),[])]
def factor1 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-66133/500000),[])]
def factor2 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-27601/200000),[])]
def factor3 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-137153/1000000),[])]
def factor4 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-100627/1000000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨358, true, (173023/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((173023/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (66133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((66133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (27601/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((27601/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (137153/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((137153/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (100627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((100627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((258709/500000),(220/251)), ((90999/500000),(164073/250000)), ((166351/1000000),(74633/100000)), ((258709/500000),(220/251)), ((24077/31250),1), ((31/251),(553493/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((258709/500000),(220/251)), ((90999/500000),(164073/250000)), ((166351/1000000),(156699/200000)), ((258709/500000),(220/251)), ((24077/31250),1), ((31/251),(553493/1000000)), ((31/251),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(24077/31250)⟩, ⟨1,6,true,(278477/1000000)⟩, ⟨2,8,false,(196761/250000)⟩, ⟨3,6,true,(7319/25000)⟩, ⟨4,7,true,(90999/500000)⟩, ⟨5,6,true,(258709/500000)⟩, ⟨6,8,true,(166351/1000000)⟩, ⟨7,8,false,(156699/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,8,false,(74633/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRpmmmmpmm
