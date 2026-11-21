module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmm

/-! The scalar contradiction of the BC/FS route Rpmmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmp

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-235335265021/6902500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((284651559993/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((130678163/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7274638426979/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((41824571879/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht5 (by rfl)
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb16 := (Bracket.fact (0,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht17
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb17 = some (Bracket.fact (3,7,9) true))
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52463386039/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52463386039/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (3,2,0,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 49, 33], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [5, 29, 19], ⟨356, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [6, 36, 30], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [7, 36, 20], ⟨379, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [63, 55, 61, 59, 18], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [64, 53, 63, 59, 18], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [61, 52, 60, 56, 17], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [66, 42, 2, 52, 20], ⟨123, true, (107401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨356, false, (380989/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [67, 40, 63, 50, 17], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 8, [64, 39, 4, 40, 14], ⟨39, true, (19703/125000)⟩⟩, ⟨.polynomial 9, [65, 39, 3, 43, 9], ⟨356, true, (6711/62500)⟩⟩, ⟨.polynomial 10, [66, 39, 1, 0, 15], ⟨36, true, (108191/1000000)⟩⟩, ⟨.polynomial 11, [57, 42, 4, 43, 17], ⟨239, true, (57321/500000)⟩⟩, ⟨.polynomial 12, [46, 41, 44, 42, 9], ⟨356, true, (129087/1000000)⟩⟩, ⟨.polynomial 13, [69, 54, 63, 59, 28], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [70, 35, 66, 46, 20], ⟨59, true, (147273/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (147273/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨239, true, (57321/500000)⟩, ⟨36, true, (108191/1000000)⟩, ⟨356, true, (6711/62500)⟩, ⟨39, true, (19703/125000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 47, 0, 1, 29], ⟨579, true, (95671/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 48, 36, 14], ⟨357, true, (67807/500000)⟩⟩, ⟨.polynomial 17, [13, 38, 65, 53, 21], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 18, [7, 38, 69, 48, 17], ⟨67, true, (94513/1000000)⟩⟩, ⟨.polynomial 19, [11, 44, 68, 56, 32], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [76, 60, 52, 78, 5, 13, 28], ⟨39, true, (34801/200000)⟩⟩, ⟨.polynomial 21, [80, 49, 62, 0, 71, 9, 26], ⟨27, true, (69513/500000)⟩⟩, ⟨.polynomial 22, [2, 3, 71, 52, 14, 42, 36], ⟨678, true, (94487/1000000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (94487/1000000)⟩, ⟨27, true, (69513/500000)⟩, ⟨39, true, (34801/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨67, true, (94513/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67807/500000)⟩, ⟨579, true, (95671/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [1, 73, 64], ⟨25, true, (162513/500000)⟩⟩, ⟨.polynomial 24, [13, 5, 54], ⟨37, true, (36963/125000)⟩⟩, ⟨.polynomial 25, [75, 6, 45], ⟨56, true, (280513/1000000)⟩⟩, ⟨.polynomial 26, [71, 68, 13], ⟨235, true, (315087/1000000)⟩⟩, ⟨.polynomial 27, [33, 59, 28], ⟨139, false, (615901/1000000)⟩⟩, ⟨.polynomial 28, [15, 33, 57], ⟨569, false, (265451/500000)⟩⟩, ⟨.polynomial 29, [12, 34, 13], ⟨379, false, (65213/125000)⟩⟩, ⟨.polynomial 30, [50, 14, 47], ⟨569, true, (281671/1000000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (281671/1000000)⟩, ⟨379, false, (65213/125000)⟩, ⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨235, true, (315087/1000000)⟩, ⟨56, true, (280513/1000000)⟩, ⟨37, true, (36963/125000)⟩, ⟨25, true, (162513/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨569, true, (281671/1000000)⟩, ⟨379, false, (65213/125000)⟩, ⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨235, true, (315087/1000000)⟩, ⟨56, true, (280513/1000000)⟩, ⟨37, true, (36963/125000)⟩, ⟨25, true, (162513/500000)⟩, ⟨678, true, (94487/1000000)⟩, ⟨27, true, (69513/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨67, true, (94513/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨36, true, (108191/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 18, 20, 26, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 67, 68, 69, 70, 72, 73, 74, 75, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [49, 1], ⟨239, true, (136717/1000000)⟩⟩, ⟨.polynomial 32, [57, 20], ⟨39, true, (7327/40000)⟩⟩, ⟨.polynomial 33, [14], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 34, [40], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [31, 50, 57, 13, 63, 30], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [32, 51, 58, 14, 21, 30], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [33, 52, 59, 15, 34, 28], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [34, 53, 60, 16, 63, 11], ⟨357, true, (136007/1000000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (136007/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨39, true, (7327/40000)⟩, ⟨239, true, (136717/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,9, false⟩, [35, 54, 61, 17, 6, 7, 27], ⟨379, false, (506893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [35, 1, 62, 15, 63, 52, 44], ⟨478, true, (121861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [36, 2, 63, 16, 23, 51], ⟨579, true, (96489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 51, 22, 26, 65, 54, 1], ⟨468, true, (31383/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 20, 62, 23, 71, 61, 60], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [32, 13, 52, 27, 10, 25, 64], ⟨16, true, (100381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [33, 3, 52, 6, 73, 21, 71], ⟨27, true, (178971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [34, 4, 53, 7, 34], ⟨357, false, (151/400)⟩⟩]
def state5 : List Endpoint := [⟨357, false, (151/400)⟩, ⟨27, true, (178971/1000000)⟩, ⟨16, true, (100381/1000000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨468, true, (31383/250000)⟩, ⟨579, true, (96489/1000000)⟩, ⟨478, true, (121861/1000000)⟩, ⟨379, false, (506893/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [7, 45, 55, 56, 8, 57], ⟨356, true, (152281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 49, 51, 53, 72, 22, 3], ⟨67, true, (12449/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [20, 47, 7, 48, 1, 59], ⟨357, true, (74623/500000)⟩⟩, ⟨.polynomial 35, [4, 72, 65], ⟨25, true, (364971/1000000)⟩⟩, ⟨.polynomial 36, [75, 70, 8], ⟨48, true, (77883/250000)⟩⟩, ⟨.polynomial 37, [74, 3, 51], ⟨56, true, (31049/100000)⟩⟩, ⟨.polynomial 38, [9, 69, 5], ⟨235, true, (3659/10000)⟩⟩, ⟨.polynomial 39, [10, 68, 63], ⟨237, true, (306619/1000000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (306619/1000000)⟩, ⟨235, true, (3659/10000)⟩, ⟨56, true, (31049/100000)⟩, ⟨48, true, (77883/250000)⟩, ⟨25, true, (364971/1000000)⟩, ⟨357, true, (74623/500000)⟩, ⟨67, true, (12449/100000)⟩, ⟨356, true, (152281/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨237, true, (306619/1000000)⟩, ⟨235, true, (3659/10000)⟩, ⟨56, true, (31049/100000)⟩, ⟨48, true, (77883/250000)⟩, ⟨25, true, (364971/1000000)⟩, ⟨357, true, (74623/500000)⟩, ⟨67, true, (12449/100000)⟩, ⟨356, true, (152281/1000000)⟩, ⟨357, false, (151/400)⟩, ⟨379, false, (506893/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨39, true, (7327/40000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 17, 20, 22, 27, 34, 36, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 54, 55, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 82, 83] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [18, 7, 33], ⟨569, false, (126927/250000)⟩⟩, ⟨.polynomial 3, [51, 16, 50, 49, 26], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 6, [52, 38, 0, 3, 26], ⟨123, true, (3711/31250)⟩⟩, ⟨.polynomial 7, [53, 17, 51, 45, 24], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 10, [52, 37, 16, 11, 22], ⟨36, true, (122759/1000000)⟩⟩, ⟨.polynomial 40, [2, 19, 47, 41, 26], ⟨138, true, (809/8000)⟩⟩, ⟨.polynomial 41, [44, 0, 43, 42, 17], ⟨358, true, (106839/1000000)⟩⟩, ⟨.polynomial 12, [12, 40, 42, 41, 16], ⟨356, true, (15471/100000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (15471/100000)⟩, ⟨358, true, (106839/1000000)⟩, ⟨138, true, (809/8000)⟩, ⟨36, true, (122759/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨123, true, (3711/31250)⟩, ⟨13, true, (108073/1000000)⟩, ⟨569, false, (126927/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [56, 35, 23, 43, 27], ⟨59, true, (159019/1000000)⟩⟩, ⟨.polynomial 15, [55, 44, 0, 14, 33], ⟨579, true, (100713/1000000)⟩⟩, ⟨.polynomial 16, [2, 0, 45, 36, 9], ⟨357, true, (157813/1000000)⟩⟩, ⟨.polynomial 17, [9, 38, 55, 47, 24], ⟨15, true, (121111/1000000)⟩⟩, ⟨.polynomial 42, [46, 2, 44, 38, 20], ⟨679, true, (18709/200000)⟩⟩, ⟨.polynomial 43, [25, 40, 57, 48, 35], ⟨139, true, (123603/1000000)⟩⟩, ⟨.polynomial 22, [7, 20, 59, 48, 10, 40, 38], ⟨678, true, (49593/500000)⟩⟩, ⟨.polynomial 44, [39, 61, 4], ⟨37, false, (312841/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (312841/500000)⟩, ⟨678, true, (49593/500000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨679, true, (18709/200000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨357, true, (157813/1000000)⟩, ⟨579, true, (100713/1000000)⟩, ⟨59, true, (159019/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 24, [11, 22, 50], ⟨37, true, (340249/1000000)⟩⟩, ⟨.polynomial 28, [9, 35, 50], ⟨569, false, (505279/1000000)⟩⟩, ⟨.polynomial 45, [52, 51, 5], ⟨379, true, (55909/200000)⟩⟩, ⟨.polynomial 30, [45, 9, 6], ⟨569, true, (143629/500000)⟩⟩, ⟨.polynomial 46, [24, 40], ⟨29, true, (9633/100000)⟩⟩, ⟨.polynomial 47, [21, 31], ⟨234, true, (63841/500000)⟩⟩, ⟨.polynomial 48, [0], ⟨123, true, (63841/500000)⟩⟩, ⟨.polynomial 33, [11], ⟨13, true, (121111/1000000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (121111/1000000)⟩, ⟨123, true, (63841/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨29, true, (9633/100000)⟩, ⟨569, true, (143629/500000)⟩, ⟨379, true, (55909/200000)⟩, ⟨569, false, (505279/1000000)⟩, ⟨37, true, (340249/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [48, 13, 70, 7, 20, 47], ⟨78, false, (307653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 14, 71, 8, 28, 62, 55], ⟨478, true, (66173/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [50, 15, 72, 9, 14, 62], ⟨157, true, (47721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [51, 16, 73, 10, 18, 62], ⟨579, true, (102267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 62, 34, 23, 31, 65, 2], ⟨468, true, (133201/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 14, 72, 35, 79, 29, 71], ⟨236, true, (125287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [48, 10, 63, 22, 54, 21], ⟨56, false, (555483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [49, 11, 64, 23, 7, 19, 75], ⟨16, true, (26799/250000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (26799/250000)⟩, ⟨56, false, (555483/1000000)⟩, ⟨236, true, (125287/1000000)⟩, ⟨468, true, (133201/1000000)⟩, ⟨579, true, (102267/1000000)⟩, ⟨157, true, (47721/500000)⟩, ⟨478, true, (66173/500000)⟩, ⟨78, false, (307653/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [50, 4, 13, 21, 82, 36, 11], ⟨27, true, (97333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [51, 5, 14, 22, 51], ⟨357, false, (371177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [52, 6, 15, 23, 52], ⟨379, false, (492909/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 22, 68, 69, 24, 70], ⟨356, true, (40179/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 9, 65, 67, 83, 38, 4], ⟨67, true, (65217/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [19, 24, 9, 63, 1, 72], ⟨357, true, (160263/1000000)⟩⟩, ⟨.polynomial 35, [5, 84, 78], ⟨25, true, (190333/500000)⟩⟩, ⟨.polynomial 36, [86, 82, 10], ⟨48, true, (319201/1000000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (319201/1000000)⟩, ⟨25, true, (190333/500000)⟩, ⟨357, true, (160263/1000000)⟩, ⟨67, true, (65217/500000)⟩, ⟨356, true, (40179/250000)⟩, ⟨379, false, (492909/1000000)⟩, ⟨357, false, (371177/1000000)⟩, ⟨27, true, (97333/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨48, true, (319201/1000000)⟩, ⟨25, true, (190333/500000)⟩, ⟨357, true, (160263/1000000)⟩, ⟨67, true, (65217/500000)⟩, ⟨356, true, (40179/250000)⟩, ⟨357, false, (371177/1000000)⟩, ⟨56, false, (555483/1000000)⟩, ⟨236, true, (125287/1000000)⟩, ⟨579, true, (102267/1000000)⟩, ⟨13, true, (121111/1000000)⟩, ⟨123, true, (63841/500000)⟩, ⟨379, true, (55909/200000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨358, true, (106839/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 9, 10, 12, 16, 17, 21, 26, 28, 33, 50, 51, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [47, 3, 28], ⟨56, true, (158217/500000)⟩⟩, ⟨.polynomial 39, [8, 41, 36], ⟨237, true, (311287/1000000)⟩⟩, ⟨.polynomial 1, [22, 6, 36], ⟨569, false, (499273/1000000)⟩⟩, ⟨.polynomial 2, [23, 5, 11], ⟨379, false, (490459/1000000)⟩⟩, ⟨.polynomial 7, [55, 18, 53, 47, 27], ⟨38, true, (98909/1000000)⟩⟩, ⟨.polynomial 8, [54, 17, 14, 41, 26], ⟨39, true, (96881/500000)⟩⟩, ⟨.polynomial 10, [55, 40, 0, 10, 26], ⟨36, true, (12707/100000)⟩⟩, ⟨.polynomial 40, [17, 21, 50, 44, 30], ⟨138, true, (10383/100000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (10383/100000)⟩, ⟨36, true, (12707/100000)⟩, ⟨39, true, (96881/500000)⟩, ⟨38, true, (98909/1000000)⟩, ⟨379, false, (490459/1000000)⟩, ⟨569, false, (499273/1000000)⟩, ⟨237, true, (311287/1000000)⟩, ⟨56, true, (158217/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [47, 0, 46, 45, 24], ⟨358, true, (107303/1000000)⟩⟩, ⟨.polynomial 12, [11, 43, 45, 44, 5], ⟨356, true, (161983/1000000)⟩⟩, ⟨.polynomial 49, [23, 12, 57, 47, 36], ⟨157, true, (95781/1000000)⟩⟩, ⟨.polynomial 14, [60, 40, 24, 47, 32], ⟨59, true, (169531/1000000)⟩⟩, ⟨.polynomial 15, [59, 48, 0, 14, 38], ⟨579, true, (52317/500000)⟩⟩, ⟨.polynomial 16, [3, 0, 49, 41, 10], ⟨357, true, (163219/1000000)⟩⟩, ⟨.polynomial 17, [23, 43, 59, 51, 31], ⟨15, true, (3077/25000)⟩⟩, ⟨.polynomial 42, [50, 2, 26, 43, 20], ⟨679, true, (96257/1000000)⟩⟩]
def state13 : List Endpoint := [⟨679, true, (96257/1000000)⟩, ⟨15, true, (3077/25000)⟩, ⟨357, true, (163219/1000000)⟩, ⟨579, true, (52317/500000)⟩, ⟨59, true, (169531/1000000)⟩, ⟨157, true, (95781/1000000)⟩, ⟨356, true, (161983/1000000)⟩, ⟨358, true, (107303/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [10, 45, 61, 52, 40], ⟨139, true, (25019/200000)⟩⟩, ⟨.polynomial 22, [8, 20, 63, 52, 12, 45, 43], ⟨678, true, (100099/1000000)⟩⟩, ⟨.polynomial 44, [44, 65, 4], ⟨37, false, (155069/250000)⟩⟩, ⟨.polynomial 24, [12, 22, 54], ⟨37, true, (43813/125000)⟩⟩, ⟨.polynomial 28, [10, 40, 54], ⟨569, false, (249003/500000)⟩⟩, ⟨.polynomial 45, [56, 55, 5], ⟨379, true, (282257/1000000)⟩⟩, ⟨.polynomial 50, [55, 53, 11], ⟨145, true, (281781/1000000)⟩⟩, ⟨.polynomial 30, [51, 10, 7], ⟨569, true, (293891/1000000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (293891/1000000)⟩, ⟨145, true, (281781/1000000)⟩, ⟨379, true, (282257/1000000)⟩, ⟨569, false, (249003/500000)⟩, ⟨37, true, (43813/125000)⟩, ⟨37, false, (155069/250000)⟩, ⟨678, true, (100099/1000000)⟩, ⟨139, true, (25019/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [25, 46], ⟨29, true, (100473/1000000)⟩⟩, ⟨.polynomial 47, [23, 40], ⟨234, true, (64813/500000)⟩⟩, ⟨.polynomial 48, [0], ⟨123, true, (64813/500000)⟩⟩, ⟨.polynomial 33, [12], ⟨13, true, (3077/25000)⟩⟩, ⟨.polynomial 34, [5], ⟨134, false, (718219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 15, 76, 9, 24, 54], ⟨78, false, (609781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 16, 77, 10, 30, 68, 62], ⟨478, true, (67561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [57, 17, 78, 11, 16, 68], ⟨157, true, (24139/250000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (24139/250000)⟩, ⟨478, true, (67561/500000)⟩, ⟨78, false, (609781/1000000)⟩, ⟨134, false, (718219/1000000)⟩, ⟨13, true, (3077/25000)⟩, ⟨123, true, (64813/500000)⟩, ⟨234, true, (64813/500000)⟩, ⟨29, true, (100473/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [58, 18, 79, 12, 20, 68], ⟨579, true, (52603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 68, 36, 26, 33, 71, 2], ⟨468, true, (16943/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 62, 37, 81, 34, 66, 0], ⟨478, true, (137993/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 17, 79, 38, 86, 33, 78], ⟨236, true, (126291/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [56, 12, 70, 26, 62, 24], ⟨56, false, (543219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [57, 13, 71, 27, 9, 22, 82], ⟨16, true, (21691/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 5, 16, 24, 89, 39, 13], ⟨27, true, (202451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [59, 6, 17, 25, 59], ⟨357, false, (182763/500000)⟩⟩]
def state16 : List Endpoint := [⟨357, false, (182763/500000)⟩, ⟨27, true, (202451/1000000)⟩, ⟨16, true, (21691/200000)⟩, ⟨56, false, (543219/1000000)⟩, ⟨236, true, (126291/1000000)⟩, ⟨478, true, (137993/1000000)⟩, ⟨468, true, (16943/125000)⟩, ⟨579, true, (52603/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, false, (182763/500000)⟩, ⟨27, true, (202451/1000000)⟩, ⟨16, true, (21691/200000)⟩, ⟨56, false, (543219/1000000)⟩, ⟨236, true, (126291/1000000)⟩, ⟨478, true, (137993/1000000)⟩, ⟨468, true, (16943/125000)⟩, ⟨579, true, (52603/500000)⟩, ⟨157, true, (24139/250000)⟩, ⟨134, false, (718219/1000000)⟩, ⟨13, true, (3077/25000)⟩, ⟨123, true, (64813/500000)⟩, ⟨379, true, (282257/1000000)⟩, ⟨569, false, (249003/500000)⟩, ⟨139, true, (25019/200000)⟩, ⟨679, true, (96257/1000000)⟩, ⟨15, true, (3077/25000)⟩, ⟨357, true, (163219/1000000)⟩, ⟨358, true, (107303/1000000)⟩, ⟨56, true, (158217/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 18, 19, 23, 24, 25, 26, 31, 39, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [24, 7, 12, 17, 24], ⟨379, false, (121141/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 16, 39, 40, 18, 41], ⟨356, true, (164521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 10, 37, 39, 54, 21, 4], ⟨67, true, (65799/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [16, 18, 10, 35, 1, 43], ⟨357, true, (41089/250000)⟩⟩, ⟨.polynomial 35, [5, 55, 49], ⟨25, true, (388451/1000000)⟩⟩, ⟨.polynomial 36, [57, 53, 11], ⟨48, true, (40193/125000)⟩⟩, ⟨.polynomial 37, [57, 3, 38], ⟨56, true, (158799/500000)⟩⟩, ⟨.polynomial 39, [11, 51, 46], ⟨237, true, (312291/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (312291/1000000)⟩, ⟨56, true, (158799/500000)⟩, ⟨48, true, (40193/125000)⟩, ⟨25, true, (388451/1000000)⟩, ⟨357, true, (41089/250000)⟩, ⟨67, true, (65799/500000)⟩, ⟨356, true, (164521/1000000)⟩, ⟨379, false, (121141/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 1, [32, 6, 46], ⟨569, false, (123867/250000)⟩⟩, ⟨.polynomial 2, [33, 5, 16], ⟨379, false, (483427/1000000)⟩⟩, ⟨.polynomial 7, [65, 28, 63, 57, 37], ⟨38, true, (98967/1000000)⟩⟩, ⟨.polynomial 8, [64, 25, 21, 51, 36], ⟨39, true, (98251/500000)⟩⟩, ⟨.polynomial 10, [65, 50, 0, 10, 36], ⟨36, true, (16081/125000)⟩⟩, ⟨.polynomial 40, [24, 31, 60, 54, 40], ⟨138, true, (52093/500000)⟩⟩, ⟨.polynomial 41, [57, 0, 56, 55, 23], ⟨358, true, (107779/1000000)⟩⟩, ⟨.polynomial 12, [11, 53, 55, 54, 5], ⟨356, true, (165127/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (165127/1000000)⟩, ⟨358, true, (107779/1000000)⟩, ⟨138, true, (52093/500000)⟩, ⟨36, true, (16081/125000)⟩, ⟨39, true, (98251/500000)⟩, ⟨38, true, (98967/1000000)⟩, ⟨379, false, (483427/1000000)⟩, ⟨569, false, (123867/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [32, 12, 67, 57, 46], ⟨157, true, (19343/200000)⟩⟩, ⟨.polynomial 14, [70, 50, 33, 57, 42], ⟨59, true, (17109/100000)⟩⟩, ⟨.polynomial 15, [69, 58, 0, 14, 48], ⟨579, true, (52859/500000)⟩⟩, ⟨.polynomial 16, [3, 0, 59, 51, 10], ⟨357, true, (165497/1000000)⟩⟩, ⟨.polynomial 17, [30, 53, 69, 61, 41], ⟨15, true, (123377/1000000)⟩⟩, ⟨.polynomial 42, [60, 2, 33, 53, 21], ⟨679, true, (98711/1000000)⟩⟩, ⟨.polynomial 43, [10, 55, 71, 62, 50], ⟨139, true, (125481/1000000)⟩⟩, ⟨.polynomial 22, [8, 20, 73, 62, 12, 55, 53], ⟨678, true, (100319/1000000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (100319/1000000)⟩, ⟨139, true, (125481/1000000)⟩, ⟨679, true, (98711/1000000)⟩, ⟨15, true, (123377/1000000)⟩, ⟨357, true, (165497/1000000)⟩, ⟨579, true, (52859/500000)⟩, ⟨59, true, (17109/100000)⟩, ⟨157, true, (19343/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [54, 75, 4], ⟨37, false, (308999/500000)⟩⟩, ⟨.polynomial 24, [12, 22, 64], ⟨37, true, (176623/500000)⟩⟩, ⟨.polynomial 28, [10, 50, 64], ⟨569, false, (247431/500000)⟩⟩, ⟨.polynomial 45, [66, 65, 5], ⟨379, true, (284711/1000000)⟩⟩, ⟨.polynomial 50, [65, 63, 11], ⟨145, true, (56543/200000)⟩⟩, ⟨.polynomial 30, [61, 10, 7], ⟨569, true, (297429/1000000)⟩⟩, ⟨.polynomial 46, [25, 56], ⟨29, true, (1602/15625)⟩⟩, ⟨.polynomial 47, [23, 51], ⟨234, true, (32511/250000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (32511/250000)⟩, ⟨29, true, (1602/15625)⟩, ⟨569, true, (297429/1000000)⟩, ⟨145, true, (56543/200000)⟩, ⟨379, true, (284711/1000000)⟩, ⟨569, false, (247431/500000)⟩, ⟨37, true, (176623/500000)⟩, ⟨37, false, (308999/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 48, [0], ⟨123, true, (32511/250000)⟩⟩, ⟨.polynomial 33, [12], ⟨13, true, (123377/1000000)⟩⟩, ⟨.polynomial 34, [5], ⟨134, false, (143457/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 15, 86, 9, 24, 64], ⟨78, false, (607497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [66, 16, 87, 10, 2, 61], ⟨137, false, (297351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [67, 17, 88, 11, 16, 78], ⟨157, true, (24233/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [68, 18, 89, 12, 20, 78], ⟨579, true, (105941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 78, 36, 26, 33, 81, 44], ⟨468, true, (68379/500000)⟩⟩]
def state21 : List Endpoint := [⟨468, true, (68379/500000)⟩, ⟨579, true, (105941/1000000)⟩, ⟨157, true, (24233/250000)⟩, ⟨137, false, (297351/500000)⟩, ⟨78, false, (607497/1000000)⟩, ⟨134, false, (143457/200000)⟩, ⟨13, true, (123377/1000000)⟩, ⟨123, true, (32511/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨468, true, (68379/500000)⟩, ⟨579, true, (105941/1000000)⟩, ⟨157, true, (24233/250000)⟩, ⟨137, false, (297351/500000)⟩, ⟨78, false, (607497/1000000)⟩, ⟨134, false, (143457/200000)⟩, ⟨13, true, (123377/1000000)⟩, ⟨123, true, (32511/250000)⟩, ⟨29, true, (1602/15625)⟩, ⟨569, true, (297429/1000000)⟩, ⟨379, true, (284711/1000000)⟩, ⟨569, false, (247431/500000)⟩, ⟨678, true, (100319/1000000)⟩, ⟨139, true, (125481/1000000)⟩, ⟨679, true, (98711/1000000)⟩, ⟨15, true, (123377/1000000)⟩, ⟨357, true, (165497/1000000)⟩, ⟨59, true, (17109/100000)⟩, ⟨356, true, (165127/1000000)⟩, ⟨358, true, (107779/1000000)⟩, ⟨237, true, (312291/1000000)⟩, ⟨56, true, (158799/500000)⟩, ⟨48, true, (40193/125000)⟩, ⟨25, true, (388451/1000000)⟩, ⟨67, true, (65799/500000)⟩, ⟨56, false, (543219/1000000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 20, 22, 24, 25, 32, 33, 34, 35, 37, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [25, 37, 24, 56, 22, 41, 0], ⟨478, true, (69809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 13, 54, 25, 61, 21, 53], ⟨236, true, (12657/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [31, 11, 45, 20, 37, 19], ⟨56, false, (53851/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [32, 12, 46, 21, 9, 18, 57], ⟨16, true, (87/800)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [33, 5, 14, 20, 64, 27, 12], ⟨27, true, (103403/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [34, 6, 15, 21, 34], ⟨357, false, (362337/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [35, 7, 16, 22, 35], ⟨379, false, (481551/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 21, 50, 51, 23, 52], ⟨356, true, (165991/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (165991/1000000)⟩, ⟨379, false, (481551/1000000)⟩, ⟨357, false, (362337/1000000)⟩, ⟨27, true, (103403/500000)⟩, ⟨16, true, (87/800)⟩, ⟨56, false, (53851/100000)⟩, ⟨236, true, (12657/100000)⟩, ⟨478, true, (69809/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 10, 48, 50, 65, 29, 4], ⟨67, true, (65917/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [20, 23, 10, 46, 1, 54], ⟨357, true, (165959/1000000)⟩⟩, ⟨.polynomial 35, [5, 66, 60], ⟨25, true, (196403/500000)⟩⟩, ⟨.polynomial 36, [68, 64, 11], ⟨48, true, (161379/500000)⟩⟩, ⟨.polynomial 37, [68, 3, 49], ⟨56, true, (158917/500000)⟩⟩, ⟨.polynomial 39, [11, 62, 57], ⟨237, true, (31257/100000)⟩⟩, ⟨.polynomial 1, [43, 6, 57], ⟨569, false, (246999/500000)⟩⟩, ⟨.polynomial 2, [44, 5, 16], ⟨379, false, (481089/1000000)⟩⟩]
def state23 : List Endpoint := [⟨379, false, (481089/1000000)⟩, ⟨569, false, (246999/500000)⟩, ⟨237, true, (31257/100000)⟩, ⟨56, true, (158917/500000)⟩, ⟨48, true, (161379/500000)⟩, ⟨25, true, (196403/500000)⟩, ⟨357, true, (165959/1000000)⟩, ⟨67, true, (65917/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [76, 35, 74, 68, 48], ⟨38, true, (49513/500000)⟩⟩, ⟨.polynomial 8, [75, 30, 23, 62, 47], ⟨39, true, (197043/1000000)⟩⟩, ⟨.polynomial 10, [76, 61, 0, 10, 47], ⟨36, true, (129151/1000000)⟩⟩, ⟨.polynomial 40, [26, 38, 71, 65, 51], ⟨138, true, (13041/125000)⟩⟩, ⟨.polynomial 41, [68, 0, 67, 66, 25], ⟨358, true, (13493/125000)⟩⟩, ⟨.polynomial 12, [11, 64, 66, 65, 5], ⟨356, true, (166239/1000000)⟩⟩, ⟨.polynomial 49, [37, 12, 78, 68, 57], ⟨157, true, (96997/1000000)⟩⟩, ⟨.polynomial 14, [81, 61, 38, 68, 53], ⟨59, true, (6853/40000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (6853/40000)⟩, ⟨157, true, (96997/1000000)⟩, ⟨356, true, (166239/1000000)⟩, ⟨358, true, (13493/125000)⟩, ⟨138, true, (13041/125000)⟩, ⟨36, true, (129151/1000000)⟩, ⟨39, true, (197043/1000000)⟩, ⟨38, true, (49513/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [80, 69, 0, 14, 59], ⟨579, true, (4243/40000)⟩⟩, ⟨.polynomial 16, [3, 0, 70, 62, 10], ⟨357, true, (41587/250000)⟩⟩, ⟨.polynomial 17, [32, 64, 80, 72, 52], ⟨15, true, (61711/500000)⟩⟩, ⟨.polynomial 42, [71, 2, 37, 64, 21], ⟨679, true, (100301/1000000)⟩⟩, ⟨.polynomial 43, [10, 66, 82, 73, 61], ⟨139, true, (62779/500000)⟩⟩, ⟨.polynomial 22, [8, 20, 84, 73, 12, 66, 64], ⟨678, true, (100379/1000000)⟩⟩, ⟨.polynomial 44, [65, 86, 4], ⟨37, false, (617147/1000000)⟩⟩, ⟨.polynomial 24, [12, 22, 75], ⟨37, true, (70797/200000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (70797/200000)⟩, ⟨37, false, (617147/1000000)⟩, ⟨678, true, (100379/1000000)⟩, ⟨139, true, (62779/500000)⟩, ⟨679, true, (100301/1000000)⟩, ⟨15, true, (61711/500000)⟩, ⟨357, true, (41587/250000)⟩, ⟨579, true, (4243/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, true, (70797/200000)⟩, ⟨37, false, (617147/1000000)⟩, ⟨678, true, (100379/1000000)⟩, ⟨139, true, (62779/500000)⟩, ⟨679, true, (100301/1000000)⟩, ⟨15, true, (61711/500000)⟩, ⟨357, true, (41587/250000)⟩, ⟨579, true, (4243/40000)⟩, ⟨59, true, (6853/40000)⟩, ⟨157, true, (96997/1000000)⟩, ⟨356, true, (166239/1000000)⟩, ⟨358, true, (13493/125000)⟩, ⟨36, true, (129151/1000000)⟩, ⟨38, true, (49513/500000)⟩, ⟨237, true, (31257/100000)⟩, ⟨56, true, (158917/500000)⟩, ⟨48, true, (161379/500000)⟩, ⟨25, true, (196403/500000)⟩, ⟨67, true, (65917/500000)⟩, ⟨56, false, (53851/100000)⟩, ⟨478, true, (69809/500000)⟩, ⟨137, false, (297351/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 23, 29, 31, 35, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [10, 25, 39], ⟨569, false, (79/160)⟩⟩, ⟨.polynomial 45, [41, 40, 5], ⟨379, true, (286301/1000000)⟩⟩, ⟨.polynomial 50, [40, 38, 11], ⟨145, true, (282997/1000000)⟩⟩, ⟨.polynomial 30, [36, 10, 7], ⟨569, true, (18711/62500)⟩⟩, ⟨.polynomial 51, [18, 25], ⟨123, true, (130863/1000000)⟩⟩, ⟨.polynomial 46, [22, 32], ⟨29, true, (103677/1000000)⟩⟩, ⟨.polynomial 33, [11], ⟨13, true, (61711/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (717003/1000000)⟩⟩]
def state26 : List Endpoint := [⟨134, false, (717003/1000000)⟩, ⟨13, true, (61711/500000)⟩, ⟨29, true, (103677/1000000)⟩, ⟨123, true, (130863/1000000)⟩, ⟨569, true, (18711/62500)⟩, ⟨145, true, (282997/1000000)⟩, ⟨379, true, (286301/1000000)⟩, ⟨569, false, (79/160)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [39, 14, 60, 8, 21, 38], ⟨78, false, (606639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [40, 15, 61, 9, 2, 35], ⟨137, false, (593723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [41, 16, 62, 10, 15, 52], ⟨157, true, (4853/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [42, 17, 63, 11, 19, 52], ⟨579, true, (106151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 52, 30, 24, 28, 55, 32], ⟨468, true, (68689/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [32, 46, 31, 65, 29, 50, 0], ⟨478, true, (70171/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 16, 63, 32, 70, 28, 62], ⟨236, true, (6333/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [40, 11, 54, 25, 46, 23], ⟨56, false, (536911/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, false, (536911/1000000)⟩, ⟨236, true, (6333/50000)⟩, ⟨478, true, (70171/500000)⟩, ⟨468, true, (68689/500000)⟩, ⟨579, true, (106151/1000000)⟩, ⟨157, true, (4853/50000)⟩, ⟨137, false, (593723/1000000)⟩, ⟨78, false, (606639/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [41, 12, 55, 26, 9, 21, 66], ⟨16, true, (27213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [42, 5, 15, 23, 73, 34, 11], ⟨27, true, (4187/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [43, 6, 16, 24, 43], ⟨357, false, (360537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [44, 7, 17, 25, 44], ⟨379, false, (48049/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 24, 59, 60, 26, 61], ⟨356, true, (83261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 10, 57, 59, 74, 36, 4], ⟨67, true, (8243/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [21, 26, 10, 55, 1, 63], ⟨357, true, (83259/500000)⟩⟩, ⟨.polynomial 35, [5, 75, 69], ⟨25, true, (7907/20000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (7907/20000)⟩, ⟨357, true, (83259/500000)⟩, ⟨67, true, (8243/62500)⟩, ⟨356, true, (83261/500000)⟩, ⟨379, false, (48049/100000)⟩, ⟨357, false, (360537/1000000)⟩, ⟨27, true, (4187/20000)⟩, ⟨16, true, (27213/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [77, 73, 11], ⟨48, true, (161689/500000)⟩⟩, ⟨.polynomial 37, [77, 3, 58], ⟨56, true, (4967/15625)⟩⟩, ⟨.polynomial 39, [11, 71, 66], ⟨237, true, (15633/50000)⟩⟩, ⟨.polynomial 1, [52, 6, 66], ⟨569, false, (493467/1000000)⟩⟩, ⟨.polynomial 2, [53, 5, 16], ⟨379, false, (1501/3125)⟩⟩, ⟨.polynomial 7, [85, 40, 83, 77, 57], ⟨38, true, (49523/500000)⟩⟩, ⟨.polynomial 8, [84, 33, 23, 71, 56], ⟨39, true, (9857/50000)⟩⟩, ⟨.polynomial 10, [85, 70, 0, 10, 56], ⟨36, true, (129311/1000000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (129311/1000000)⟩, ⟨39, true, (9857/50000)⟩, ⟨38, true, (49523/500000)⟩, ⟨379, false, (1501/3125)⟩, ⟨569, false, (493467/1000000)⟩, ⟨237, true, (15633/50000)⟩, ⟨56, true, (4967/15625)⟩, ⟨48, true, (161689/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨36, true, (129311/1000000)⟩, ⟨39, true, (9857/50000)⟩, ⟨38, true, (49523/500000)⟩, ⟨379, false, (1501/3125)⟩, ⟨569, false, (493467/1000000)⟩, ⟨237, true, (15633/50000)⟩, ⟨56, true, (4967/15625)⟩, ⟨48, true, (161689/500000)⟩, ⟨25, true, (7907/20000)⟩, ⟨357, true, (83259/500000)⟩, ⟨67, true, (8243/62500)⟩, ⟨357, false, (360537/1000000)⟩, ⟨56, false, (536911/1000000)⟩, ⟨478, true, (70171/500000)⟩, ⟨137, false, (593723/1000000)⟩, ⟨134, false, (717003/1000000)⟩, ⟨13, true, (61711/500000)⟩, ⟨123, true, (130863/1000000)⟩, ⟨379, true, (286301/1000000)⟩, ⟨15, true, (61711/500000)⟩, ⟨358, true, (13493/125000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 18, 22, 24, 25, 27, 30, 37, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [17, 20, 47, 41, 27], ⟨138, true, (52237/500000)⟩⟩, ⟨.polynomial 41, [44, 0, 43, 42, 16], ⟨358, true, (27003/250000)⟩⟩, ⟨.polynomial 12, [11, 40, 42, 41, 5], ⟨356, true, (83307/500000)⟩⟩, ⟨.polynomial 49, [22, 12, 54, 44, 33], ⟨157, true, (24271/250000)⟩⟩, ⟨.polynomial 14, [57, 37, 23, 44, 29], ⟨59, true, (1071/6250)⟩⟩, ⟨.polynomial 15, [56, 45, 0, 14, 35], ⟨579, true, (106191/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 46, 38, 10], ⟨357, true, (166647/1000000)⟩⟩, ⟨.polynomial 17, [23, 40, 56, 48, 28], ⟨15, true, (123429/1000000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (123429/1000000)⟩, ⟨357, true, (166647/1000000)⟩, ⟨579, true, (106191/1000000)⟩, ⟨59, true, (1071/6250)⟩, ⟨157, true, (24271/250000)⟩, ⟨356, true, (83307/500000)⟩, ⟨358, true, (27003/250000)⟩, ⟨138, true, (52237/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [47, 2, 26, 40, 19], ⟨679, true, (50621/500000)⟩⟩, ⟨.polynomial 43, [10, 42, 58, 49, 37], ⟨139, true, (125571/1000000)⟩⟩, ⟨.polynomial 22, [8, 20, 60, 49, 12, 42, 40], ⟨678, true, (50199/500000)⟩⟩, ⟨.polynomial 44, [41, 62, 4], ⟨37, false, (38553/62500)⟩⟩, ⟨.polynomial 24, [12, 22, 51], ⟨37, true, (354199/1000000)⟩⟩, ⟨.polynomial 28, [10, 37, 51], ⟨569, false, (3947/8000)⟩⟩, ⟨.polynomial 45, [53, 52, 5], ⟨379, true, (143621/500000)⟩⟩, ⟨.polynomial 50, [52, 50, 11], ⟨145, true, (70771/250000)⟩⟩]
def state31 : List Endpoint := [⟨145, true, (70771/250000)⟩, ⟨379, true, (143621/500000)⟩, ⟨569, false, (3947/8000)⟩, ⟨37, true, (354199/1000000)⟩, ⟨37, false, (38553/62500)⟩, ⟨678, true, (50199/500000)⟩, ⟨139, true, (125571/1000000)⟩, ⟨679, true, (50621/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [48, 10, 7], ⟨569, true, (300433/1000000)⟩⟩, ⟨.polynomial 51, [22, 31], ⟨123, true, (82/625)⟩⟩, ⟨.polynomial 46, [26, 44], ⟨29, true, (104349/1000000)⟩⟩, ⟨.polynomial 33, [11], ⟨13, true, (123429/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (179229/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [51, 14, 72, 8, 23, 50], ⟨78, false, (303169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [52, 15, 73, 9, 2, 47], ⟨137, false, (29669/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [53, 16, 74, 10, 15, 64], ⟨157, true, (97103/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (97103/1000000)⟩, ⟨137, false, (29669/50000)⟩, ⟨78, false, (303169/500000)⟩, ⟨134, false, (179229/250000)⟩, ⟨13, true, (123429/1000000)⟩, ⟨29, true, (104349/1000000)⟩, ⟨123, true, (82/625)⟩, ⟨569, true, (300433/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [54, 17, 75, 11, 19, 64], ⟨579, true, (106217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 64, 35, 25, 32, 67, 38], ⟨468, true, (137657/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 58, 36, 77, 33, 62, 0], ⟨478, true, (140639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 16, 75, 37, 82, 32, 74], ⟨236, true, (126691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [52, 11, 66, 25, 58, 23], ⟨56, false, (536381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [53, 12, 67, 26, 9, 21, 78], ⟨16, true, (108899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [54, 5, 15, 23, 85, 38, 11], ⟨27, true, (210849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [55, 6, 16, 24, 55], ⟨357, false, (35953/100000)⟩⟩]
def state33 : List Endpoint := [⟨357, false, (35953/100000)⟩, ⟨27, true, (210849/1000000)⟩, ⟨16, true, (108899/1000000)⟩, ⟨56, false, (536381/1000000)⟩, ⟨236, true, (126691/1000000)⟩, ⟨478, true, (140639/1000000)⟩, ⟨468, true, (137657/1000000)⟩, ⟨579, true, (106217/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨357, false, (35953/100000)⟩, ⟨27, true, (210849/1000000)⟩, ⟨16, true, (108899/1000000)⟩, ⟨56, false, (536381/1000000)⟩, ⟨236, true, (126691/1000000)⟩, ⟨478, true, (140639/1000000)⟩, ⟨468, true, (137657/1000000)⟩, ⟨579, true, (106217/1000000)⟩, ⟨157, true, (97103/1000000)⟩, ⟨137, false, (29669/50000)⟩, ⟨134, false, (179229/250000)⟩, ⟨13, true, (123429/1000000)⟩, ⟨123, true, (82/625)⟩, ⟨379, true, (143621/500000)⟩, ⟨569, false, (3947/8000)⟩, ⟨139, true, (125571/1000000)⟩, ⟨679, true, (50621/500000)⟩, ⟨15, true, (123429/1000000)⟩, ⟨357, true, (166647/1000000)⟩, ⟨358, true, (27003/250000)⟩, ⟨56, true, (4967/15625)⟩, ⟨139, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 17, 18, 22, 23, 24, 25, 30, 38, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [24, 7, 13, 18, 24], ⟨379, false, (3841/8000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 17, 39, 40, 19, 41], ⟨356, true, (83353/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 10, 37, 39, 54, 22, 4], ⟨67, true, (26381/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [17, 19, 10, 35, 1, 43], ⟨357, true, (83353/500000)⟩⟩, ⟨.polynomial 35, [5, 55, 49], ⟨25, true, (396849/1000000)⟩⟩, ⟨.polynomial 36, [57, 53, 11], ⟨48, true, (323657/1000000)⟩⟩, ⟨.polynomial 37, [57, 3, 38], ⟨56, true, (63581/200000)⟩⟩, ⟨.polynomial 39, [11, 51, 46], ⟨237, true, (312691/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (312691/1000000)⟩, ⟨56, true, (63581/200000)⟩, ⟨48, true, (323657/1000000)⟩, ⟨25, true, (396849/1000000)⟩, ⟨357, true, (83353/500000)⟩, ⟨67, true, (26381/200000)⟩, ⟨356, true, (83353/500000)⟩, ⟨379, false, (3841/8000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 1, [32, 6, 46], ⟨569, false, (493283/1000000)⟩⟩, ⟨.polynomial 2, [33, 5, 16], ⟨379, false, (240033/500000)⟩⟩, ⟨.polynomial 7, [65, 29, 63, 57, 37], ⟨38, true, (49527/500000)⟩⟩, ⟨.polynomial 8, [64, 26, 22, 51, 36], ⟨39, true, (39431/200000)⟩⟩, ⟨.polynomial 10, [65, 50, 0, 10, 36], ⟨36, true, (129363/1000000)⟩⟩, ⟨.polynomial 40, [25, 32, 60, 54, 40], ⟨138, true, (52267/500000)⟩⟩, ⟨.polynomial 41, [57, 0, 56, 55, 24], ⟨358, true, (21607/200000)⟩⟩, ⟨.polynomial 12, [11, 53, 55, 54, 5], ⟨356, true, (83369/500000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (83369/500000)⟩, ⟨358, true, (21607/200000)⟩, ⟨138, true, (52267/500000)⟩, ⟨36, true, (129363/1000000)⟩, ⟨39, true, (39431/200000)⟩, ⟨38, true, (49527/500000)⟩, ⟨379, false, (240033/500000)⟩, ⟨569, false, (493283/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [33, 12, 67, 57, 46], ⟨157, true, (12139/125000)⟩⟩, ⟨.polynomial 14, [70, 50, 34, 57, 42], ⟨59, true, (85683/500000)⟩⟩, ⟨.polynomial 15, [69, 58, 0, 14, 48], ⟨579, true, (106229/1000000)⟩⟩, ⟨.polynomial 16, [3, 0, 59, 51, 10], ⟨357, true, (41687/250000)⟩⟩, ⟨.polynomial 17, [31, 53, 69, 61, 41], ⟨15, true, (12343/100000)⟩⟩, ⟨.polynomial 42, [60, 2, 34, 53, 21], ⟨679, true, (101779/1000000)⟩⟩, ⟨.polynomial 43, [10, 55, 71, 62, 50], ⟨139, true, (125573/1000000)⟩⟩, ⟨.polynomial 22, [8, 20, 73, 62, 12, 55, 53], ⟨678, true, (25101/250000)⟩⟩]
def state36 : List Endpoint := [⟨678, true, (25101/250000)⟩, ⟨139, true, (125573/1000000)⟩, ⟨679, true, (101779/1000000)⟩, ⟨15, true, (12343/100000)⟩, ⟨357, true, (41687/250000)⟩, ⟨579, true, (106229/1000000)⟩, ⟨59, true, (85683/500000)⟩, ⟨157, true, (12139/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [54, 75, 4], ⟨37, false, (616747/1000000)⟩⟩, ⟨.polynomial 24, [12, 22, 64], ⟨37, true, (88567/250000)⟩⟩, ⟨.polynomial 28, [10, 50, 64], ⟨569, false, (493251/1000000)⟩⟩, ⟨.polynomial 45, [66, 65, 5], ⟨379, true, (287779/1000000)⟩⟩, ⟨.polynomial 50, [65, 63, 11], ⟨145, true, (35389/125000)⟩⟩, ⟨.polynomial 30, [61, 10, 7], ⟨569, true, (18813/62500)⟩⟩, ⟨.polynomial 51, [22, 39], ⟨123, true, (131317/1000000)⟩⟩, ⟨.polynomial 46, [26, 57], ⟨29, true, (13093/125000)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (13093/125000)⟩, ⟨123, true, (131317/1000000)⟩, ⟨569, true, (18813/62500)⟩, ⟨145, true, (35389/125000)⟩, ⟨379, true, (287779/1000000)⟩, ⟨569, false, (493251/1000000)⟩, ⟨37, true, (88567/250000)⟩, ⟨37, false, (616747/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 33, [11], ⟨13, true, (12343/100000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (89611/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 14, 85, 8, 23, 63], ⟨78, false, (151559/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [65, 15, 86, 9, 2, 60], ⟨137, false, (118653/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [66, 16, 87, 10, 15, 77], ⟨157, true, (48559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [67, 17, 88, 11, 19, 77], ⟨579, true, (106237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 18, 89, 12, 87, 15, 71], ⟨179, true, (12057/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 78, 36, 26, 33, 81, 44], ⟨468, true, (137773/1000000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (137773/1000000)⟩, ⟨179, true, (12057/125000)⟩, ⟨579, true, (106237/1000000)⟩, ⟨157, true, (48559/500000)⟩, ⟨137, false, (118653/200000)⟩, ⟨78, false, (151559/250000)⟩, ⟨134, false, (89611/125000)⟩, ⟨13, true, (12343/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨468, true, (137773/1000000)⟩, ⟨179, true, (12057/125000)⟩, ⟨579, true, (106237/1000000)⟩, ⟨157, true, (48559/500000)⟩, ⟨137, false, (118653/200000)⟩, ⟨78, false, (151559/250000)⟩, ⟨134, false, (89611/125000)⟩, ⟨13, true, (12343/100000)⟩, ⟨29, true, (13093/125000)⟩, ⟨123, true, (131317/1000000)⟩, ⟨569, true, (18813/62500)⟩, ⟨379, true, (287779/1000000)⟩, ⟨569, false, (493251/1000000)⟩, ⟨678, true, (25101/250000)⟩, ⟨139, true, (125573/1000000)⟩, ⟨679, true, (101779/1000000)⟩, ⟨15, true, (12343/100000)⟩, ⟨357, true, (41687/250000)⟩, ⟨59, true, (85683/500000)⟩, ⟨356, true, (83369/500000)⟩, ⟨358, true, (21607/200000)⟩, ⟨237, true, (312691/1000000)⟩, ⟨56, true, (63581/200000)⟩, ⟨48, true, (323657/1000000)⟩, ⟨25, true, (396849/1000000)⟩, ⟨67, true, (26381/200000)⟩, ⟨56, false, (536381/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 20, 22, 24, 25, 32, 33, 34, 35, 37, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [26, 37, 25, 56, 23, 41, 0], ⟨478, true, (28151/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 14, 54, 26, 61, 22, 53], ⟨236, true, (126701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [31, 12, 45, 21, 37, 20], ⟨56, false, (33513/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [32, 13, 46, 22, 10, 19, 57], ⟨16, true, (54461/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [33, 6, 15, 21, 64, 28, 12], ⟨27, true, (105863/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [34, 7, 16, 22, 34], ⟨357, false, (358973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [35, 8, 17, 23, 35], ⟨379, false, (120001/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 22, 50, 51, 24, 52], ⟨356, true, (10423/62500)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (10423/62500)⟩, ⟨379, false, (120001/250000)⟩, ⟨357, false, (358973/1000000)⟩, ⟨27, true, (105863/500000)⟩, ⟨16, true, (54461/500000)⟩, ⟨56, false, (33513/62500)⟩, ⟨236, true, (126701/1000000)⟩, ⟨478, true, (28151/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 11, 48, 50, 65, 30, 4], ⟨67, true, (131911/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [21, 24, 11, 46, 1, 54], ⟨357, true, (10423/62500)⟩⟩, ⟨.polynomial 35, [5, 66, 60], ⟨25, true, (198863/500000)⟩⟩, ⟨.polynomial 36, [68, 64, 11], ⟨48, true, (323773/1000000)⟩⟩, ⟨.polynomial 37, [68, 3, 49], ⟨56, true, (317911/1000000)⟩⟩, ⟨.polynomial 39, [11, 62, 57], ⟨237, true, (312701/1000000)⟩⟩, ⟨.polynomial 1, [43, 6, 57], ⟨569, false, (493221/1000000)⟩⟩, ⟨.polynomial 2, [44, 5, 17], ⟨379, false, (29999/62500)⟩⟩]
def state40 : List Endpoint := [⟨379, false, (29999/62500)⟩, ⟨569, false, (493221/1000000)⟩, ⟨237, true, (312701/1000000)⟩, ⟨56, true, (317911/1000000)⟩, ⟨48, true, (323773/1000000)⟩, ⟨25, true, (198863/500000)⟩, ⟨357, true, (10423/62500)⟩, ⟨67, true, (131911/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 7, [76, 36, 74, 68, 48], ⟨38, true, (99057/1000000)⟩⟩, ⟨.polynomial 8, [75, 31, 24, 62, 47], ⟨39, true, (98579/500000)⟩⟩, ⟨.polynomial 10, [76, 61, 0, 10, 47], ⟨36, true, (6469/50000)⟩⟩, ⟨.polynomial 40, [28, 39, 71, 65, 51], ⟨138, true, (20911/200000)⟩⟩, ⟨.polynomial 41, [68, 0, 67, 66, 26], ⟨358, true, (108043/1000000)⟩⟩, ⟨.polynomial 12, [11, 64, 66, 65, 5], ⟨356, true, (166779/1000000)⟩⟩, ⟨.polynomial 49, [38, 12, 78, 68, 57], ⟨157, true, (97121/1000000)⟩⟩, ⟨.polynomial 14, [81, 61, 39, 68, 53], ⟨59, true, (171367/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (171367/1000000)⟩, ⟨157, true, (97121/1000000)⟩, ⟨356, true, (166779/1000000)⟩, ⟨358, true, (108043/1000000)⟩, ⟨138, true, (20911/200000)⟩, ⟨36, true, (6469/50000)⟩, ⟨39, true, (98579/500000)⟩, ⟨38, true, (99057/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 15, [80, 69, 0, 14, 59], ⟨579, true, (53121/500000)⟩⟩, ⟨.polynomial 16, [3, 0, 70, 62, 10], ⟨357, true, (166783/1000000)⟩⟩, ⟨.polynomial 42, [70, 1, 37, 63, 20], ⟨679, true, (102079/1000000)⟩⟩, ⟨.polynomial 43, [9, 65, 81, 72, 60], ⟨139, true, (62787/500000)⟩⟩, ⟨.polynomial 22, [7, 19, 83, 72, 11, 65, 63], ⟨678, true, (100407/1000000)⟩⟩, ⟨.polynomial 44, [64, 85, 3], ⟨37, false, (77089/125000)⟩⟩, ⟨.polynomial 24, [11, 21, 74], ⟨37, true, (354291/1000000)⟩⟩, ⟨.polynomial 28, [9, 60, 74], ⟨569, false, (49321/100000)⟩⟩]
def state42 : List Endpoint := [⟨569, false, (49321/100000)⟩, ⟨37, true, (354291/1000000)⟩, ⟨37, false, (77089/125000)⟩, ⟨678, true, (100407/1000000)⟩, ⟨139, true, (62787/500000)⟩, ⟨679, true, (102079/1000000)⟩, ⟨357, true, (166783/1000000)⟩, ⟨579, true, (53121/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨569, false, (49321/100000)⟩, ⟨37, true, (354291/1000000)⟩, ⟨37, false, (77089/125000)⟩, ⟨678, true, (100407/1000000)⟩, ⟨139, true, (62787/500000)⟩, ⟨679, true, (102079/1000000)⟩, ⟨357, true, (166783/1000000)⟩, ⟨579, true, (53121/500000)⟩, ⟨59, true, (171367/1000000)⟩, ⟨157, true, (97121/1000000)⟩, ⟨356, true, (166779/1000000)⟩, ⟨358, true, (108043/1000000)⟩, ⟨36, true, (6469/50000)⟩, ⟨38, true, (99057/1000000)⟩, ⟨237, true, (312701/1000000)⟩, ⟨56, true, (317911/1000000)⟩, ⟨48, true, (323773/1000000)⟩, ⟨25, true, (198863/500000)⟩, ⟨67, true, (131911/1000000)⟩, ⟨56, false, (33513/62500)⟩, ⟨478, true, (28151/200000)⟩, ⟨179, true, (12057/125000)⟩, ⟨137, false, (118653/200000)⟩, ⟨13, true, (12343/100000)⟩, ⟨15, true, (12343/100000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 23, 29, 31, 33, 36, 39, 48, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [41, 40, 5], ⟨379, true, (288079/1000000)⟩⟩, ⟨.polynomial 50, [40, 38, 10], ⟨145, true, (283121/1000000)⟩⟩, ⟨.polynomial 30, [36, 9, 7], ⟨569, true, (301321/1000000)⟩⟩, ⟨.polynomial 51, [17, 25], ⟨123, true, (131357/1000000)⟩⟩, ⟨.polynomial 46, [21, 33], ⟨29, true, (6561/62500)⟩⟩, ⟨.polynomial 34, [3], ⟨134, false, (716879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [38, 12, 59, 7, 19, 37], ⟨78, false, (606201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [39, 13, 60, 8, 31, 50], ⟨157, true, (97123/1000000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (97123/1000000)⟩, ⟨78, false, (606201/1000000)⟩, ⟨134, false, (716879/1000000)⟩, ⟨29, true, (6561/62500)⟩, ⟨123, true, (131357/1000000)⟩, ⟨569, true, (301321/1000000)⟩, ⟨145, true, (283121/1000000)⟩, ⟨379, true, (288079/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [40, 14, 61, 9, 16, 50], ⟨579, true, (26561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [11, 50, 27, 21, 25, 53, 29], ⟨468, true, (137819/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 44, 28, 63, 26, 48, 0], ⟨478, true, (70399/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 14, 61, 29, 68, 25, 60], ⟨236, true, (25341/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [39, 9, 52, 22, 44, 20], ⟨56, false, (10723/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [40, 10, 53, 23, 36, 37, 64], ⟨16, true, (21787/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [41, 5, 13, 20, 71, 31, 9], ⟨27, true, (42447/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [42, 6, 14, 21, 42], ⟨357, false, (179333/500000)⟩⟩]
def state44 : List Endpoint := [⟨357, false, (179333/500000)⟩, ⟨27, true, (42447/200000)⟩, ⟨16, true, (21787/200000)⟩, ⟨56, false, (10723/20000)⟩, ⟨236, true, (25341/200000)⟩, ⟨478, true, (70399/500000)⟩, ⟨468, true, (137819/1000000)⟩, ⟨579, true, (26561/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [43, 7, 15, 22, 43], ⟨379, false, (239981/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 22, 57, 58, 23, 59], ⟨356, true, (166789/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 10, 55, 57, 72, 33, 4], ⟨67, true, (65957/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [19, 24, 10, 53, 1, 61], ⟨357, true, (166789/1000000)⟩⟩, ⟨.polynomial 35, [5, 73, 67], ⟨25, true, (79647/200000)⟩⟩, ⟨.polynomial 36, [75, 71, 11], ⟨48, true, (323819/1000000)⟩⟩, ⟨.polynomial 37, [75, 3, 56], ⟨56, true, (158957/500000)⟩⟩, ⟨.polynomial 39, [11, 69, 64], ⟨237, true, (62541/200000)⟩⟩]
def state45 : List Endpoint := [⟨237, true, (62541/200000)⟩, ⟨56, true, (158957/500000)⟩, ⟨48, true, (323819/1000000)⟩, ⟨25, true, (79647/200000)⟩, ⟨357, true, (166789/1000000)⟩, ⟨67, true, (65957/500000)⟩, ⟨356, true, (166789/1000000)⟩, ⟨379, false, (239981/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 1, [51, 6, 64], ⟨569, false, (1233/2500)⟩⟩, ⟨.polynomial 2, [52, 5, 16], ⟨379, false, (119989/250000)⟩⟩, ⟨.polynomial 7, [83, 37, 81, 75, 56], ⟨38, true, (49529/500000)⟩⟩, ⟨.polynomial 8, [82, 31, 50, 69, 55], ⟨39, true, (197159/1000000)⟩⟩, ⟨.polynomial 10, [83, 68, 0, 10, 55], ⟨36, true, (25877/200000)⟩⟩, ⟨.polynomial 40, [25, 40, 78, 72, 59], ⟨138, true, (52281/500000)⟩⟩, ⟨.polynomial 41, [75, 0, 74, 73, 24], ⟨358, true, (54023/500000)⟩⟩, ⟨.polynomial 12, [11, 71, 73, 72, 5], ⟨356, true, (166793/1000000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (166793/1000000)⟩, ⟨358, true, (54023/500000)⟩, ⟨138, true, (52281/500000)⟩, ⟨36, true, (25877/200000)⟩, ⟨39, true, (197159/1000000)⟩, ⟨38, true, (49529/500000)⟩, ⟨379, false, (119989/250000)⟩, ⟨569, false, (1233/2500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨356, true, (166793/1000000)⟩, ⟨358, true, (54023/500000)⟩, ⟨36, true, (25877/200000)⟩, ⟨39, true, (197159/1000000)⟩, ⟨38, true, (49529/500000)⟩, ⟨569, false, (1233/2500)⟩, ⟨237, true, (62541/200000)⟩, ⟨56, true, (158957/500000)⟩, ⟨48, true, (323819/1000000)⟩, ⟨25, true, (79647/200000)⟩, ⟨357, true, (166789/1000000)⟩, ⟨67, true, (65957/500000)⟩, ⟨357, false, (179333/500000)⟩, ⟨56, false, (10723/20000)⟩, ⟨478, true, (70399/500000)⟩, ⟨379, true, (288079/1000000)⟩, ⟨59, true, (171367/1000000)⟩, ⟨179, true, (12057/125000)⟩, ⟨13, true, (12343/100000)⟩, ⟨15, true, (12343/100000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 19, 21, 31, 40, 53, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 49, [19, 10, 46, 37, 26], ⟨157, true, (24281/250000)⟩⟩, ⟨.polynomial 15, [47, 37, 17, 11, 27], ⟨579, true, (53123/500000)⟩⟩, ⟨.polynomial 16, [2, 0, 38, 30, 7], ⟨357, true, (83397/500000)⟩⟩, ⟨.polynomial 42, [38, 1, 18, 31, 15], ⟨679, true, (51123/500000)⟩⟩, ⟨.polynomial 22, [5, 15, 49, 39, 8, 32, 30], ⟨678, true, (12551/125000)⟩⟩, ⟨.polynomial 44, [31, 51, 2], ⟨37, false, (616701/1000000)⟩⟩, ⟨.polynomial 24, [8, 17, 41], ⟨37, true, (354299/1000000)⟩⟩, ⟨.polynomial 28, [7, 29, 41], ⟨569, false, (123299/250000)⟩⟩]
def state47 : List Endpoint := [⟨569, false, (123299/250000)⟩, ⟨37, true, (354299/1000000)⟩, ⟨37, false, (616701/1000000)⟩, ⟨678, true, (12551/125000)⟩, ⟨679, true, (51123/500000)⟩, ⟨357, true, (83397/500000)⟩, ⟨579, true, (53123/500000)⟩, ⟨157, true, (24281/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 29, [5, 30, 6], ⟨379, false, (479949/1000000)⟩⟩, ⟨.polynomial 45, [44, 43, 5], ⟨379, true, (144123/500000)⟩⟩, ⟨.polynomial 30, [38, 8, 6], ⟨569, true, (75373/250000)⟩⟩, ⟨.polynomial 31, [17, 2], ⟨239, true, (41499/250000)⟩⟩, ⟨.polynomial 46, [21, 36], ⟨29, true, (10511/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [39, 10, 59, 6, 17, 38], ⟨78, false, (60619/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [40, 11, 60, 7, 30, 50], ⟨579, true, (106247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 50, 26, 17, 23, 53, 29], ⟨468, true, (34459/250000)⟩⟩]
def state48 : List Endpoint := [⟨468, true, (34459/250000)⟩, ⟨579, true, (106247/1000000)⟩, ⟨78, false, (60619/100000)⟩, ⟨29, true, (10511/100000)⟩, ⟨239, true, (41499/250000)⟩, ⟨569, true, (75373/250000)⟩, ⟨379, true, (144123/500000)⟩, ⟨379, false, (479949/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 44, 27, 62, 24, 48, 0], ⟨478, true, (70407/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 12, 60, 28, 66, 23, 59], ⟨236, true, (63353/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [40, 7, 52, 18, 67, 27, 5], ⟨26, true, (133381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [41, 8, 53, 19, 37, 38, 63], ⟨16, true, (54471/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [42, 5, 10, 17, 69, 29, 7], ⟨27, true, (212527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [43, 6, 11, 18, 43], ⟨357, false, (11203/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [44, 7, 12, 19, 44], ⟨379, false, (119987/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 19, 57, 58, 20, 59], ⟨356, true, (41699/250000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (41699/250000)⟩, ⟨379, false, (119987/250000)⟩, ⟨357, false, (11203/31250)⟩, ⟨27, true, (212527/1000000)⟩, ⟨16, true, (54471/500000)⟩, ⟨26, true, (133381/1000000)⟩, ⟨236, true, (63353/500000)⟩, ⟨478, true, (70407/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 23, 55, 57, 71, 31, 4], ⟨67, true, (32979/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [17, 21, 10, 53, 1, 61], ⟨357, true, (41699/250000)⟩⟩, ⟨.polynomial 35, [5, 72, 66], ⟨25, true, (398527/1000000)⟩⟩, ⟨.polynomial 37, [73, 2, 55], ⟨56, true, (79479/250000)⟩⟩, ⟨.polynomial 39, [10, 67, 63], ⟨237, true, (156353/500000)⟩⟩, ⟨.polynomial 1, [51, 5, 63], ⟨569, false, (493193/1000000)⟩⟩, ⟨.polynomial 2, [52, 4, 15], ⟨379, false, (239973/500000)⟩⟩, ⟨.polynomial 4, [80, 76, 4, 35, 57], ⟨28, true, (29669/250000)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (29669/250000)⟩, ⟨379, false, (239973/500000)⟩, ⟨569, false, (493193/1000000)⟩, ⟨237, true, (156353/500000)⟩, ⟨56, true, (79479/250000)⟩, ⟨25, true, (398527/1000000)⟩, ⟨357, true, (41699/250000)⟩, ⟨67, true, (32979/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨28, true, (29669/250000)⟩, ⟨379, false, (239973/500000)⟩, ⟨569, false, (493193/1000000)⟩, ⟨237, true, (156353/500000)⟩, ⟨56, true, (79479/250000)⟩, ⟨25, true, (398527/1000000)⟩, ⟨357, true, (41699/250000)⟩, ⟨357, false, (11203/31250)⟩, ⟨26, true, (133381/1000000)⟩, ⟨236, true, (63353/500000)⟩, ⟨478, true, (70407/500000)⟩, ⟨579, true, (106247/1000000)⟩, ⟨239, true, (41499/250000)⟩, ⟨379, true, (144123/500000)⟩, ⟨39, true, (197159/1000000)⟩, ⟨59, true, (171367/1000000)⟩, ⟨179, true, (12057/125000)⟩, ⟨15, true, (12343/100000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 10, 13, 14, 15, 17, 20, 22, 35, 48, 49, 51, 52, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [42, 40, 0, 17, 22], ⟨18, true, (7173/62500)⟩⟩, ⟨.polynomial 12, [7, 30, 32, 31, 2], ⟨356, true, (166797/1000000)⟩⟩, ⟨.polynomial 49, [19, 8, 43, 34, 23], ⟨157, true, (777/8000)⟩⟩, ⟨.polynomial 16, [1, 14, 34, 26, 5], ⟨357, true, (83399/500000)⟩⟩, ⟨.polynomial 42, [34, 15, 17, 27, 11], ⟨679, true, (51169/500000)⟩⟩, ⟨.polynomial 53, [8, 20, 18, 10, 17, 46, 26], ⟨279, true, (209811/1000000)⟩⟩, ⟨.polynomial 54, [37, 14, 21, 15, 20, 42, 27], ⟨269, true, (75651/500000)⟩⟩, ⟨.polynomial 55, [24, 17, 6, 35, 47, 33, 25], ⟨47, true, (110321/1000000)⟩⟩]
def state51 : List Endpoint := [⟨47, true, (110321/1000000)⟩, ⟨269, true, (75651/500000)⟩, ⟨279, true, (209811/1000000)⟩, ⟨679, true, (51169/500000)⟩, ⟨357, true, (83399/500000)⟩, ⟨157, true, (777/8000)⟩, ⟨356, true, (166797/1000000)⟩, ⟨18, true, (7173/62500)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [29, 49, 4], ⟨37, false, (616697/1000000)⟩⟩, ⟨.polynomial 56, [1, 50, 37], ⟨45, true, (296321/1000000)⟩⟩, ⟨.polynomial 26, [19, 46, 8], ⟨235, true, (386503/1000000)⟩⟩, ⟨.polynomial 57, [46, 5, 22], ⟨259, true, (204529/500000)⟩⟩, ⟨.polynomial 29, [8, 31, 23], ⟨379, false, (59993/125000)⟩⟩, ⟨.polynomial 45, [43, 42, 8], ⟨379, true, (144169/500000)⟩⟩, ⟨.polynomial 50, [42, 40, 11], ⟨145, true, (453/1600)⟩⟩, ⟨.polynomial 30, [38, 26, 10], ⟨569, true, (60317/200000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (60317/200000)⟩, ⟨145, true, (453/1600)⟩, ⟨379, true, (144169/500000)⟩, ⟨379, false, (59993/125000)⟩, ⟨259, true, (204529/500000)⟩, ⟨235, true, (386503/1000000)⟩, ⟨45, true, (296321/1000000)⟩, ⟨37, false, (616697/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 34, [1], ⟨134, false, (1147/1600)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,5, true⟩, [36, 1, 46, 15, 36], ⟨356, false, (89601/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [37, 29, 4, 14, 37], ⟨357, false, (89601/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [6, 14, 48, 49, 15, 50], ⟨356, true, (166799/1000000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (166799/1000000)⟩, ⟨357, false, (89601/250000)⟩, ⟨356, false, (89601/250000)⟩, ⟨134, false, (1147/1600)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-386503/1000000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-204529/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((1147/1600),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-60317/200000),[])]
def factor5 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-106247/1000000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-12057/125000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-166799/1000000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-83399/500000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((89601/250000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-75651/500000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-209811/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-79479/250000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,3,8,5) [6, 7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[4, 11]), (1,[0, 4]), (1,[10]), ((-93/125),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation28
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (133194681/100000000)
end CoordinateRelation28
def factor28 : Polynomial := [((220/251),[2, 11]), ((11431864931/25100000000),[0, 2]), ((-11431864931/25100000000),[0, 10]), ((-133194681/100000000),[4, 11]), ((133194681/100000000),[10]), ((-133194681/100000000),[2])]
namespace CoordinateRelation29
def terms : SignedPoly := earSupportTerms (3,7,9,1,0) true (132779529/100000000)
end CoordinateRelation29
def factor29 : Polynomial := [((-71109829/100000000),[2, 5]), ((71109829/100000000),[0, 2]), ((-132779529/100000000),[0, 8]), ((132779529/100000000),[5, 8])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (32592681/25000000)
end CoordinateRelation30
def factor30 : Polynomial := [((220/251),[2, 11]), ((-2680762931/6275000000),[5, 10]), ((2680762931/6275000000),[2, 5]), ((-32592681/25000000),[4, 11]), ((32592681/25000000),[10]), ((-32592681/25000000),[2])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-398527/1000000),[])]
def factor33 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((1147/1600),[])]
def factor38 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((89601/250000),[])]
def factor41 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-156353/500000),[])]
namespace CoordinateRelation48
def rel : Relation := Relation.quad (2,4,5,7) [6] false
end CoordinateRelation48
def factor48 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 9]), (-1,[1, 9]), (-1,[8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (386503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((386503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (204529/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((204529/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (453/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((453/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (60317/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((60317/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (106247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((106247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (12057/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((12057/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (166799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((166799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (83399/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((83399/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (89601/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((89601/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (75651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((75651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (209811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((209811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (79479/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((79479/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,3,8,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (5443/10000) (133194681/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (5443/10000) (296321/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (296321/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 7 9 1 0 true (5369/10000) (621/2000) (3049/10000) (132779529/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,7,9) true (5369/10000) (144169/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨379, true, (144169/500000)⟩) (by decide +kernel)))
      (square_floor hs (7,9,1) true (621/2000) (12057/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨179, true, (12057/125000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    have hU := hb (⟨37, false, (616697/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,7)) ≤ (((616697/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,1)) :=
      Bracket.read_sound (b := (0,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (133/250) (32592681/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (133/250) (453/1600) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (453/1600)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (398527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((398527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (1147/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((1147/1600):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (89601/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((89601/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨237, true, (156353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((156353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation48.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation48.rel.index facts true).getD [] = (CoordinateRelation48.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.rel.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((387/2500),(131671/500000)), ((121629/500000),(142947/500000)), ((101643/125000),(418423/500000)), ((652509/1000000),(330623/500000)), ((101643/125000),(418423/500000)), ((76073/100000),(818123/1000000)), ((511199/1000000),(27161/40000)), ((143861/500000),(248363/500000)), ((309007/500000),(779/1250)), ((153081/200000),(387071/500000)), ((120471/125000),1), ((387/2500),(227103/1000000)), ((65083/500000),(153483/1000000)), ((188069/200000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(61249/125000)), ((63751/125000),(220/251)), ((23343/55000),(39967/50000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((58903/250000),(735587/1000000)), ((43301/200000),(599483/1000000)), ((73903/500000),(22987/31250)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(61249/125000)⟩, ⟨0,2,true,(63751/125000)⟩, ⟨1,4,true,(532563/1000000)⟩, ⟨1,12,false,(467437/1000000)⟩, ⟨2,4,true,(780049/1000000)⟩, ⟨2,12,false,(36499/200000)⟩, ⟨3,3,false,(39967/50000)⟩, ⟨4,7,false,(599483/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(61249/125000)), ((63751/125000),(220/251)), ((23343/55000),(39967/50000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((247923/1000000),(11089/15625)), ((43301/200000),(599483/1000000)), ((4552/15625),(709697/1000000)), ((258709/500000),(8589/10000)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨5,9,false,(8589/10000)⟩, ⟨6,8,true,(37507/200000)⟩, ⟨7,6,true,(247923/1000000)⟩, ⟨8,6,false,(732697/1000000)⟩, ⟨9,8,false,(731899/1000000)⟩, ⟨10,6,false,(11089/15625)⟩, ⟨11,8,false,(709697/1000000)⟩, ⟨12,8,true,(4552/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(61249/125000)), ((780049/1000000),(862393/1000000)), ((546327/1000000),(39967/50000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((7173/20000),(11089/15625)), ((43301/200000),(13913/25000)), ((318377/1000000),(709697/1000000)), ((258709/500000),(842499/1000000)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(274807/1000000)⟩, ⟨14,8,true,(318377/1000000)⟩, ⟨15,7,false,(13913/25000)⟩, ⟨16,9,false,(842499/1000000)⟩, ⟨17,6,true,(7173/20000)⟩, ⟨18,2,true,(780049/1000000)⟩, ⟨19,2,false,(862393/1000000)⟩, ⟨19,3,true,(546327/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(364533/1000000)), ((24779/200000),(61249/125000)), ((780049/1000000),(862393/1000000)), ((546327/1000000),(39967/50000)), ((780049/1000000),(862393/1000000)), ((158277/250000),(109267/125000)), ((7173/20000),(11089/15625)), ((43301/200000),(13913/25000)), ((318377/1000000),(709697/1000000)), ((258709/500000),(842499/1000000)), ((144633/200000),1), ((31/251),(376519/1000000)), ((24779/200000),(36499/200000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨19,11,false,(376519/1000000)⟩, ⟨20,4,false,(862393/1000000)⟩, ⟨21,5,false,(109267/125000)⟩, ⟨22,0,false,(364533/1000000)⟩, ⟨22,5,true,(158277/250000)⟩, ⟨22,12,true,(24779/200000)⟩, ⟨23,1,true,(24779/200000)⟩, ⟨24,10,true,(144633/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125931/1000000),(364533/1000000)), ((8277/62500),(61249/125000)), ((780049/1000000),(862393/1000000)), ((546327/1000000),(39967/50000)), ((780049/1000000),(862393/1000000)), ((158277/250000),(109267/125000)), ((7173/20000),(11089/15625)), ((43301/200000),(538211/1000000)), ((417753/1000000),(709697/1000000)), ((258709/500000),(842499/1000000)), ((819883/1000000),1), ((31/251),(376519/1000000)), ((24779/200000),(36499/200000)), ((138849/200000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(538211/1000000)⟩, ⟨26,10,true,(19893/25000)⟩, ⟨27,13,true,(138849/200000)⟩, ⟨28,10,true,(203611/250000)⟩, ⟨29,8,true,(417753/1000000)⟩, ⟨30,10,true,(819883/1000000)⟩, ⟨31,0,true,(125931/1000000)⟩, ⟨32,1,true,(8277/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125931/1000000),(364533/1000000)), ((8277/62500),(47589/100000)), ((780049/1000000),(430797/500000)), ((22009/40000),(39967/50000)), ((780049/1000000),(862393/1000000)), ((317767/500000),(109267/125000)), ((7173/20000),(11089/15625)), ((43301/200000),(538211/1000000)), ((417753/1000000),(709697/1000000)), ((258709/500000),(842499/1000000)), ((232863/250000),1), ((31851/250000),(14271/40000)), ((124297/1000000),(36499/200000)), ((138849/200000),1)]
def cutGroup5 : List Cut := [⟨33,11,false,(14271/40000)⟩, ⟨34,5,true,(317767/500000)⟩, ⟨34,12,true,(124297/1000000)⟩, ⟨35,11,true,(31851/250000)⟩, ⟨0,1,false,(47589/100000)⟩, ⟨36,2,false,(430797/500000)⟩, ⟨36,3,true,(22009/40000)⟩, ⟨36,10,true,(232863/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125931/1000000),(364533/1000000)), ((8277/62500),(47589/100000)), ((780049/1000000),(430797/500000)), ((22009/40000),(737309/1000000)), ((199807/250000),(862393/1000000)), ((317767/500000),(874001/1000000)), ((7173/20000),(347613/500000)), ((43301/200000),(538211/1000000)), ((417753/1000000),(709697/1000000)), ((258709/500000),(842499/1000000)), ((232863/250000),1), ((31851/250000),(14271/40000)), ((124297/1000000),(168393/1000000)), ((12436/15625),1)]
def cutGroup6 : List Cut := [⟨37,3,false,(739811/1000000)⟩, ⟨2,4,true,(199807/250000)⟩, ⟨2,12,false,(168393/1000000)⟩, ⟨3,3,false,(737309/1000000)⟩, ⟨38,13,true,(89271/125000)⟩, ⟨39,5,false,(874001/1000000)⟩, ⟨39,13,true,(12436/15625)⟩, ⟨10,6,false,(347613/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125931/1000000),(364533/1000000)), ((8277/62500),(47589/100000)), ((780049/1000000),(430797/500000)), ((22009/40000),(737309/1000000)), ((199807/250000),(862393/1000000)), ((317767/500000),(874001/1000000)), ((425797/1000000),(347613/500000)), ((109779/500000),(51953/100000)), ((264767/500000),(69547/100000)), ((167301/250000),(40057/50000)), ((232863/250000),1), ((31851/250000),(14271/40000)), ((124297/1000000),(168393/1000000)), ((12436/15625),1)]
def cutGroup7 : List Cut := [⟨40,6,true,(425797/1000000)⟩, ⟨11,8,false,(69547/100000)⟩, ⟨12,8,true,(26973/62500)⟩, ⟨41,9,true,(167301/250000)⟩, ⟨15,7,false,(51953/100000)⟩, ⟨16,8,true,(264767/500000)⟩, ⟨16,9,false,(40057/50000)⟩, ⟨42,7,true,(109779/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127543/1000000),(364533/1000000)), ((8277/62500),(47589/100000)), ((199807/250000),(847483/1000000)), ((22009/40000),(737309/1000000)), ((199807/250000),(430797/500000)), ((317767/500000),(874001/1000000)), ((117213/250000),(347613/500000)), ((244773/1000000),(51953/100000)), ((264767/500000),(346267/500000)), ((167301/250000),(40057/50000)), ((232863/250000),1), ((127543/1000000),(14271/40000)), ((124297/1000000),(168393/1000000)), ((12436/15625),1)]
def cutGroup8 : List Cut := [⟨43,6,true,(117213/250000)⟩, ⟨43,7,true,(244773/1000000)⟩, ⟨44,8,false,(346267/500000)⟩, ⟨18,2,true,(199807/250000)⟩, ⟨18,4,false,(430797/500000)⟩, ⟨45,0,true,(127543/1000000)⟩, ⟨46,11,true,(127543/1000000)⟩, ⟨19,2,false,(847483/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((6503/50000),(79781/250000)), ((8277/62500),(47589/100000)), ((199807/250000),(847483/1000000)), ((118151/200000),(737309/1000000)), ((199807/250000),(847483/1000000)), ((339911/500000),(871403/1000000)), ((117213/250000),(347613/500000)), ((244773/1000000),(51953/100000)), ((264767/500000),(346267/500000)), ((167301/250000),(40057/50000)), ((232863/250000),1), ((127543/1000000),(274097/1000000)), ((125023/1000000),(168393/1000000)), ((12436/15625),1)]
def cutGroup9 : List Cut := [⟨19,3,true,(118151/200000)⟩, ⟨19,11,false,(274097/1000000)⟩, ⟨20,4,false,(847483/1000000)⟩, ⟨21,5,false,(871403/1000000)⟩, ⟨22,0,false,(79781/250000)⟩, ⟨22,5,true,(339911/500000)⟩, ⟨22,12,true,(125023/1000000)⟩, ⟨31,0,true,(6503/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((6503/50000),(79781/250000)), ((188103/1000000),(23049/50000)), ((199807/250000),(84403/100000)), ((604253/1000000),(737309/1000000)), ((199807/250000),(847483/1000000)), ((682339/1000000),(871403/1000000)), ((117213/250000),(347613/500000)), ((244773/1000000),(51953/100000)), ((264767/500000),(346267/500000)), ((167301/250000),(40057/50000)), ((120471/125000),1), ((141041/1000000),(274097/1000000)), ((15681/125000),(168393/1000000)), ((12436/15625),1)]
def cutGroup10 : List Cut := [⟨32,1,true,(188103/1000000)⟩, ⟨34,5,true,(682339/1000000)⟩, ⟨34,12,true,(15681/125000)⟩, ⟨35,11,true,(141041/1000000)⟩, ⟨0,1,false,(23049/50000)⟩, ⟨36,2,false,(84403/100000)⟩, ⟨36,3,true,(604253/1000000)⟩, ⟨36,10,true,(120471/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((6503/50000),(79781/250000)), ((188103/1000000),(56713/125000)), ((199807/250000),(84403/100000)), ((604253/1000000),(181203/250000)), ((101643/125000),(847483/1000000)), ((682339/1000000),(435599/500000)), ((117213/250000),(681659/1000000)), ((244773/1000000),(51953/100000)), ((264767/500000),(346267/500000)), ((167301/250000),(40057/50000)), ((120471/125000),1), ((141041/1000000),(274097/1000000)), ((15681/125000),(153483/1000000)), ((839097/1000000),1)]
def cutGroup11 : List Cut := [⟨37,3,false,(725551/1000000)⟩, ⟨2,4,true,(101643/125000)⟩, ⟨2,12,false,(153483/1000000)⟩, ⟨3,3,false,(181203/250000)⟩, ⟨39,5,false,(435599/500000)⟩, ⟨39,13,true,(839097/1000000)⟩, ⟨47,1,false,(56713/125000)⟩, ⟨8,6,false,(681659/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((6503/50000),(79781/250000)), ((188103/1000000),(56713/125000)), ((199807/250000),(84403/100000)), ((604253/1000000),(181203/250000)), ((101643/125000),(847483/1000000)), ((682339/1000000),(435599/500000)), ((511199/1000000),(27161/40000)), ((244773/1000000),(248363/500000)), ((309007/500000),(679999/1000000)), ((2257/3125),(387071/500000)), ((120471/125000),1), ((141041/1000000),(274097/1000000)), ((15681/125000),(153483/1000000)), ((839097/1000000),1)]
def cutGroup12 : List Cut := [⟨9,8,false,(340339/500000)⟩, ⟨10,6,false,(27161/40000)⟩, ⟨11,8,false,(679999/1000000)⟩, ⟨41,9,true,(2257/3125)⟩, ⟨15,7,false,(248363/500000)⟩, ⟨16,8,true,(309007/500000)⟩, ⟨16,9,false,(387071/500000)⟩, ⟨43,6,true,(511199/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((387/2500),(79781/250000)), ((121629/500000),(56713/125000)), ((101643/125000),(418423/500000)), ((604253/1000000),(181203/250000)), ((101643/125000),(84403/100000)), ((682339/1000000),(435599/500000)), ((511199/1000000),(27161/40000)), ((143861/500000),(248363/500000)), ((309007/500000),(133109/200000)), ((2257/3125),(387071/500000)), ((120471/125000),1), ((387/2500),(274097/1000000)), ((15681/125000),(153483/1000000)), ((839097/1000000),1)]
def cutGroup13 : List Cut := [⟨43,7,true,(143861/500000)⟩, ⟨44,1,true,(121629/500000)⟩, ⟨44,8,false,(133109/200000)⟩, ⟨18,2,true,(101643/125000)⟩, ⟨18,4,false,(84403/100000)⟩, ⟨45,0,true,(387/2500)⟩, ⟨46,11,true,(387/2500)⟩, ⟨19,2,false,(418423/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((387/2500),(131671/500000)), ((121629/500000),(142947/500000)), ((101643/125000),(418423/500000)), ((652509/1000000),(181203/250000)), ((101643/125000),(418423/500000)), ((76073/100000),(108659/125000)), ((511199/1000000),(27161/40000)), ((143861/500000),(248363/500000)), ((309007/500000),(133109/200000)), ((2257/3125),(387071/500000)), ((120471/125000),1), ((387/2500),(227103/1000000)), ((65083/500000),(153483/1000000)), ((839097/1000000),1)]
def cutGroup14 : List Cut := [⟨19,3,true,(652509/1000000)⟩, ⟨19,11,false,(227103/1000000)⟩, ⟨20,4,false,(418423/500000)⟩, ⟨21,5,false,(108659/125000)⟩, ⟨22,0,false,(131671/500000)⟩, ⟨22,5,true,(76073/100000)⟩, ⟨22,12,true,(65083/500000)⟩, ⟨48,1,false,(142947/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨48,3,false,(330623/500000)⟩, ⟨48,8,false,(779/1250)⟩, ⟨48,9,true,(153081/200000)⟩, ⟨27,5,false,(818123/1000000)⟩, ⟨27,13,true,(188069/200000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-77222308889/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28549927943/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((87497656909/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-158805767/625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2482102241/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-50626846273/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-169999107821/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-161769029827/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-5625159383/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-126827133059/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-47127902137/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-21151606707/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-110561236113/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((-60843491403/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-224261117911/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  exact ht15

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1328042939/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 false
      [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((41226921241/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 4) (W 7) (W 9)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmp
