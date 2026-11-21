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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (4,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-52135249479/862812500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((34217731007/687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((49730593/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2279861999837/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1026812451533/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((6077295546569/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨469, false, (41996827603/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (41996827603/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((41996827603/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (65273183/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((65273183/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26215380153/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26215380153/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 71, 45], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [80, 74, 78, 77, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [81, 72, 80, 77, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [79, 69, 78, 75, 17], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [63, 57, 61, 60, 14], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [84, 49, 81, 67, 17], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [55, 44, 53, 48, 10], ⟨346, true, (11851/125000)⟩⟩, ⟨.polynomial 7, [56, 35, 54, 38, 9], ⟨347, true, (22731/200000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (22731/200000)⟩, ⟨346, true, (11851/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 63, 79, 73, 27], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [80, 63, 79, 64, 28], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [87, 40, 78, 70, 17], ⟨14, true, (62889/500000)⟩⟩, ⟨.polynomial 11, [9, 37, 79, 57, 15], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [6, 45, 82, 60, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [70, 35, 8, 41, 14], ⟨279, true, (115117/1000000)⟩⟩, ⟨.polynomial 14, [38, 8, 52, 84, 57, 80, 27], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 15, [87, 52, 81, 6, 85, 54, 14], ⟨568, true, (18589/125000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (18589/125000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨279, true, (115117/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (62889/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 54, 72, 63, 75, 59, 27], ⟨456, true, (6461/62500)⟩⟩, ⟨.polynomial 17, [95, 48, 72, 6, 88, 77, 20], ⟨27, true, (133977/1000000)⟩⟩, ⟨.polynomial 18, [7, 8, 49, 88, 87, 51, 18], ⟨47, true, (53427/500000)⟩⟩, ⟨.polynomial 19, [4, 87, 91, 59, 15, 45, 36], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 20, [7, 87, 90, 59, 14, 45, 37], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [3, 92, 76], ⟨25, true, (319977/1000000)⟩⟩, ⟨.polynomial 22, [86, 78, 7], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 23, [82, 79, 6], ⟨245, true, (9043/31250)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (9043/31250)⟩, ⟨235, true, (320179/1000000)⟩, ⟨25, true, (319977/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨169, true, (57/500)⟩, ⟨47, true, (53427/500000)⟩, ⟨27, true, (133977/1000000)⟩, ⟨456, true, (6461/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 75, 8], ⟨258, true, (41839/125000)⟩⟩, ⟨.polynomial 25, [80, 11, 48], ⟨259, true, (301117/1000000)⟩⟩, ⟨.polynomial 26, [18, 62, 54], ⟨349, true, (59931/200000)⟩⟩, ⟨.polynomial 27, [18, 63, 50], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 28, [70, 66, 8], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 29, [64], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 30, [76], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [50, 86, 102, 13, 110, 48], ⟨37, false, (627687/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (59931/200000)⟩, ⟨259, true, (301117/1000000)⟩, ⟨258, true, (41839/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [51, 87, 103, 14, 29, 46], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [52, 88, 104, 15, 54, 45], ⟨237, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [53, 89, 105, 16, 54, 44], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 90, 106, 17, 111, 12], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 91, 107, 18, 106, 11], ⟨578, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [55, 30, 111, 33, 106, 78, 68], ⟨167, true, (113609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 23, 110, 34, 106, 9, 64], ⟨169, true, (15889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 78, 106, 35, 109, 26, 2], ⟨568, true, (96399/500000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (96399/500000)⟩, ⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨578, true, (34663/250000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨78, false, (626307/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (96399/500000)⟩, ⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (59931/200000)⟩, ⟨259, true, (301117/1000000)⟩, ⟨245, true, (9043/31250)⟩, ⟨25, true, (319977/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨47, true, (53427/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (62889/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 16, 18, 19, 21, 27, 28, 29, 34, 40, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 81, 82, 86, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 102, 103, 106, 107, 108, 110, 111, 112, 114, 116, 117, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [32, 48, 72, 15, 70, 44, 40], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 15, 69, 70, 78, 68, 67], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [7, 53, 61, 0, 14, 59, 50], ⟨456, true, (127679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [31, 0, 64, 67, 79, 21, 20], ⟨16, true, (99417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [32, 1, 65, 68, 66, 15], ⟨269, true, (33531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [33, 2, 66, 69, 71, 60, 21], ⟨368, true, (23409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [34, 3, 67, 70, 33, 52], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 48, 59, 10, 84, 20, 83], ⟨27, true, (165249/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (165249/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨368, true, (23409/250000)⟩, ⟨269, true, (33531/250000)⟩, ⟨16, true, (99417/1000000)⟩, ⟨456, true, (127679/1000000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨179, true, (118069/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [30, 9, 58, 61, 64, 18], ⟨346, true, (12199/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [31, 10, 59, 62, 63, 18], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [32, 11, 60, 63, 33, 50], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 52, 56, 59, 85, 84, 7], ⟨67, true, (124089/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 48, 54, 55, 30, 8, 82], ⟨17, true, (98807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [6, 49, 55, 56, 75, 8], ⟨279, true, (122697/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 16, 53, 55, 71, 70, 5], ⟨347, true, (30141/200000)⟩⟩, ⟨.polynomial 31, [7, 87, 75], ⟨25, true, (351249/1000000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (351249/1000000)⟩, ⟨347, true, (30141/200000)⟩, ⟨279, true, (122697/1000000)⟩, ⟨17, true, (98807/1000000)⟩, ⟨67, true, (124089/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (12199/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 32, [88, 4, 55], ⟨56, true, (310089/1000000)⟩⟩, ⟨.polynomial 33, [15, 78, 7], ⟨235, true, (349903/1000000)⟩⟩, ⟨.polynomial 34, [16, 77, 69], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 35, [17, 14, 69], ⟨239, true, (347743/1000000)⟩⟩, ⟨.polynomial 36, [84, 81, 17], ⟨245, true, (313679/1000000)⟩⟩, ⟨.polynomial 37, [82, 79, 21], ⟨258, true, (189399/500000)⟩⟩, ⟨.polynomial 38, [82, 8, 59], ⟨259, true, (308697/1000000)⟩⟩, ⟨.polynomial 39, [8, 72, 65], ⟨349, true, (67341/200000)⟩⟩]
def state7 : List Endpoint := [⟨349, true, (67341/200000)⟩, ⟨259, true, (308697/1000000)⟩, ⟨258, true, (189399/500000)⟩, ⟨245, true, (313679/1000000)⟩, ⟨239, true, (347743/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (349903/1000000)⟩, ⟨56, true, (310089/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [27, 73, 61], ⟨359, true, (322693/1000000)⟩⟩, ⟨.polynomial 41, [78, 76, 27], ⟨137, true, (299609/1000000)⟩⟩, ⟨.polynomial 42, [79, 76, 27], ⟨139, true, (34489/100000)⟩⟩, ⟨.polynomial 43, [72, 69, 26], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 1, [105, 45, 104, 103, 63], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [106, 100, 13, 48, 62], ⟨28, true, (28147/250000)⟩⟩, ⟨.polynomial 3, [105, 98, 49, 13, 61], ⟨36, true, (13503/125000)⟩⟩, ⟨.polynomial 44, [97, 93, 11, 94, 55], ⟨234, true, (110533/1000000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (110533/1000000)⟩, ⟨36, true, (13503/125000)⟩, ⟨28, true, (28147/250000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨359, true, (322693/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨234, true, (110533/1000000)⟩, ⟨36, true, (13503/125000)⟩, ⟨28, true, (28147/250000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨359, true, (322693/1000000)⟩, ⟨349, true, (67341/200000)⟩, ⟨259, true, (308697/1000000)⟩, ⟨258, true, (189399/500000)⟩, ⟨245, true, (313679/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (349903/1000000)⟩, ⟨56, true, (310089/1000000)⟩, ⟨25, true, (351249/1000000)⟩, ⟨17, true, (98807/1000000)⟩, ⟨67, true, (124089/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨27, true, (165249/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨368, true, (23409/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨125, false, (26215380153/31500500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 24, 25, 26, 30, 36, 37, 39, 40, 48, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 100, 102, 103, 104, 106, 107, 108, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [67, 9, 66, 65, 35], ⟨269, true, (67573/500000)⟩⟩, ⟨.polynomial 45, [78, 60, 4, 14, 41], ⟨123, true, (5839/50000)⟩⟩, ⟨.polynomial 5, [79, 29, 77, 71, 38], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 46, [1, 30, 72, 62, 39], ⟨138, true, (100869/1000000)⟩⟩, ⟨.polynomial 47, [66, 0, 64, 63, 30], ⟨358, true, (26699/250000)⟩⟩, ⟨.polynomial 48, [5, 58, 16, 65, 30], ⟨248, true, (128927/1000000)⟩⟩, ⟨.polynomial 49, [66, 58, 14, 59, 31], ⟨489, true, (32649/250000)⟩⟩, ⟨.polynomial 9, [80, 17, 79, 71, 49], ⟨578, true, (72297/500000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (72297/500000)⟩, ⟨489, true, (32649/250000)⟩, ⟨248, true, (128927/1000000)⟩, ⟨358, true, (26699/250000)⟩, ⟨138, true, (100869/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨123, true, (5839/50000)⟩, ⟨269, true, (67573/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [84, 12, 79, 76, 41], ⟨14, true, (6513/50000)⟩⟩, ⟨.polynomial 11, [12, 56, 80, 68, 39], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 13, [76, 53, 9, 59, 30], ⟨279, true, (3839/31250)⟩⟩, ⟨.polynomial 50, [9, 84, 17, 26, 23, 1, 51], ⟨127, true, (85137/500000)⟩⟩, ⟨.polynomial 14, [57, 9, 68, 84, 19, 82, 49], ⟨356, true, (139001/1000000)⟩⟩, ⟨.polynomial 51, [7, 69, 6, 35, 79, 34, 45], ⟨346, true, (105791/1000000)⟩⟩, ⟨.polynomial 18, [5, 6, 65, 86, 30, 67, 42], ⟨47, true, (22057/200000)⟩⟩, ⟨.polynomial 20, [10, 32, 87, 72, 12, 61, 55], ⟨678, true, (99131/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (99131/1000000)⟩, ⟨47, true, (22057/200000)⟩, ⟨346, true, (105791/1000000)⟩, ⟨356, true, (139001/1000000)⟩, ⟨127, true, (85137/500000)⟩, ⟨279, true, (3839/31250)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (6513/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [38, 81, 3], ⟨235, true, (17631/50000)⟩⟩, ⟨.polynomial 25, [81, 6, 61], ⟨259, true, (19303/62500)⟩⟩, ⟨.polynomial 52, [30, 41], ⟨234, true, (63841/500000)⟩⟩, ⟨.polynomial 53, [0], ⟨123, true, (63841/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 84, 93, 39, 22, 58], ⟨78, false, (625047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 85, 94, 40, 96, 4], ⟨357, true, (70533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [63, 8, 96, 23, 38, 28, 73], ⟨167, true, (7289/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 10, 37, 24, 94, 28, 70], ⟨169, true, (91057/500000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (91057/500000)⟩, ⟨167, true, (7289/62500)⟩, ⟨357, true, (70533/500000)⟩, ⟨78, false, (625047/1000000)⟩, ⟨123, true, (63841/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨259, true, (19303/62500)⟩, ⟨235, true, (17631/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 78, 97, 9, 95, 28, 71], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 95, 42, 102, 37, 94], ⟨236, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [50, 83, 89, 0, 37, 88, 80], ⟨456, true, (65697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [62, 0, 92, 94, 103, 18, 17], ⟨16, true, (100057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 1, 93, 95, 94, 10], ⟨269, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 2, 94, 96, 98, 89, 24], ⟨368, true, (94859/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 78, 18, 94, 11, 92, 91], ⟨347, true, (157599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 79, 37, 9, 108, 46, 107], ⟨27, true, (45319/250000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (45319/250000)⟩, ⟨347, true, (157599/1000000)⟩, ⟨368, true, (94859/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨16, true, (100057/1000000)⟩, ⟨456, true, (65697/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨179, true, (15181/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (45319/250000)⟩, ⟨347, true, (157599/1000000)⟩, ⟨368, true, (94859/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨16, true, (100057/1000000)⟩, ⟨456, true, (65697/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨179, true, (15181/125000)⟩, ⟨169, true, (91057/500000)⟩, ⟨167, true, (7289/62500)⟩, ⟨357, true, (70533/500000)⟩, ⟨123, true, (63841/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (6513/50000)⟩, ⟨358, true, (26699/250000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨56, true, (310089/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 22, 23, 27, 29, 46, 50, 52, 55, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 41, 44, 47, 67, 17, 4], ⟨67, true, (2019/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [20, 37, 43, 44, 15, 5, 65], ⟨17, true, (49783/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [21, 38, 44, 45, 61, 5], ⟨279, true, (122851/1000000)⟩⟩, ⟨.polynomial 31, [3, 69, 60], ⟨25, true, (91819/250000)⟩⟩, ⟨.polynomial 32, [70, 3, 43], ⟨56, true, (19701/62500)⟩⟩, ⟨.polynomial 34, [11, 61, 55], ⟨237, true, (4856/15625)⟩⟩, ⟨.polynomial 36, [66, 64, 11], ⟨245, true, (158697/500000)⟩⟩, ⟨.polynomial 39, [8, 55, 49], ⟨349, true, (343599/1000000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (343599/1000000)⟩, ⟨245, true, (158697/500000)⟩, ⟨237, true, (4856/15625)⟩, ⟨56, true, (19701/62500)⟩, ⟨25, true, (91819/250000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨17, true, (49783/500000)⟩, ⟨67, true, (2019/15625)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [18, 56, 45], ⟨359, true, (163533/500000)⟩⟩, ⟨.polynomial 41, [60, 59, 18], ⟨137, true, (9457/31250)⟩⟩, ⟨.polynomial 42, [61, 59, 18], ⟨139, true, (184057/500000)⟩⟩, ⟨.polynomial 43, [55, 53, 18], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 1, [82, 25, 81, 80, 47], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 2, [83, 78, 9, 29, 46], ⟨28, true, (11461/100000)⟩⟩, ⟨.polynomial 3, [82, 77, 30, 9, 46], ⟨36, true, (54401/500000)⟩⟩, ⟨.polynomial 5, [85, 30, 83, 77, 45], ⟨38, true, (12363/125000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (12363/125000)⟩, ⟨36, true, (54401/500000)⟩, ⟨28, true, (11461/100000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (184057/500000)⟩, ⟨137, true, (9457/31250)⟩, ⟨359, true, (163533/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [27, 31, 78, 68, 46], ⟨138, true, (103823/1000000)⟩⟩, ⟨.polynomial 47, [72, 0, 70, 69, 40], ⟨358, true, (53651/500000)⟩⟩, ⟨.polynomial 48, [30, 64, 11, 71, 40], ⟨248, true, (33817/250000)⟩⟩, ⟨.polynomial 49, [72, 64, 11, 65, 41], ⟨489, true, (132691/1000000)⟩⟩, ⟨.polynomial 10, [89, 8, 84, 81, 48], ⟨14, true, (26173/200000)⟩⟩, ⟨.polynomial 11, [8, 61, 85, 73, 46], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 14, [60, 6, 71, 87, 13, 85, 53], ⟨356, true, (69911/500000)⟩⟩, ⟨.polynomial 51, [4, 72, 3, 29, 82, 25, 50], ⟨346, true, (108351/1000000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (108351/1000000)⟩, ⟨356, true, (69911/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (26173/200000)⟩, ⟨489, true, (132691/1000000)⟩, ⟨248, true, (33817/250000)⟩, ⟨358, true, (53651/500000)⟩, ⟨138, true, (103823/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 20, [6, 23, 89, 74, 8, 63, 57], ⟨678, true, (99949/1000000)⟩⟩, ⟨.polynomial 54, [10, 24, 75], ⟨37, true, (165509/500000)⟩⟩, ⟨.polynomial 22, [32, 84, 3], ⟨235, true, (178803/500000)⟩⟩, ⟨.polynomial 52, [21, 47], ⟨234, true, (129417/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨123, true, (129417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [64, 86, 95, 29, 15, 61], ⟨78, false, (24991/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 87, 96, 30, 98, 3], ⟨357, true, (70869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [65, 7, 98, 16, 29, 21, 75], ⟨167, true, (58537/500000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (58537/500000)⟩, ⟨357, true, (70869/500000)⟩, ⟨78, false, (24991/40000)⟩, ⟨123, true, (129417/1000000)⟩, ⟨234, true, (129417/1000000)⟩, ⟨235, true, (178803/500000)⟩, ⟨37, true, (165509/500000)⟩, ⟨678, true, (99949/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 9, 27, 17, 96, 21, 72], ⟨169, true, (9597/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 99, 7, 97, 22, 73], ⟨179, true, (12219/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 97, 33, 104, 28, 96], ⟨236, true, (125417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [56, 85, 91, 0, 28, 90, 82], ⟨456, true, (65981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 0, 94, 96, 105, 15, 14], ⟨16, true, (5007/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 1, 95, 97, 99, 90, 19], ⟨368, true, (94927/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 79, 28, 7, 108, 34, 107], ⟨27, true, (93849/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 80, 83, 86, 106, 34, 2], ⟨67, true, (65029/500000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (65029/500000)⟩, ⟨27, true, (93849/500000)⟩, ⟨368, true, (94927/1000000)⟩, ⟨16, true, (5007/50000)⟩, ⟨456, true, (65981/500000)⟩, ⟨236, true, (125417/1000000)⟩, ⟨179, true, (12219/100000)⟩, ⟨169, true, (9597/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (65029/500000)⟩, ⟨27, true, (93849/500000)⟩, ⟨368, true, (94927/1000000)⟩, ⟨16, true, (5007/50000)⟩, ⟨456, true, (65981/500000)⟩, ⟨236, true, (125417/1000000)⟩, ⟨179, true, (12219/100000)⟩, ⟨169, true, (9597/50000)⟩, ⟨167, true, (58537/500000)⟩, ⟨357, true, (70869/500000)⟩, ⟨123, true, (129417/1000000)⟩, ⟨234, true, (129417/1000000)⟩, ⟨346, true, (108351/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (26173/200000)⟩, ⟨358, true, (53651/500000)⟩, ⟨38, true, (12363/125000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 18, 19, 22, 24, 37, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 35, 41, 42, 14, 3, 63], ⟨17, true, (24917/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [19, 9, 39, 41, 55, 54, 13], ⟨347, true, (158007/1000000)⟩⟩, ⟨.polynomial 31, [3, 67, 58], ⟨25, true, (186849/500000)⟩⟩, ⟨.polynomial 32, [68, 3, 41], ⟨56, true, (158029/500000)⟩⟩, ⟨.polynomial 34, [9, 59, 53], ⟨237, true, (311417/1000000)⟩⟩, ⟨.polynomial 36, [64, 62, 9], ⟨245, true, (158981/500000)⟩⟩, ⟨.polynomial 39, [4, 53, 47], ⟨349, true, (344007/1000000)⟩⟩, ⟨.polynomial 40, [16, 54, 43], ⟨359, true, (163869/500000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (163869/500000)⟩, ⟨349, true, (344007/1000000)⟩, ⟨245, true, (158981/500000)⟩, ⟨237, true, (311417/1000000)⟩, ⟨56, true, (158029/500000)⟩, ⟨25, true, (186849/500000)⟩, ⟨347, true, (158007/1000000)⟩, ⟨17, true, (24917/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [58, 57, 16], ⟨137, true, (151537/500000)⟩⟩, ⟨.polynomial 42, [59, 57, 16], ⟨139, true, (18897/50000)⟩⟩, ⟨.polynomial 43, [53, 51, 16], ⟨149, true, (30819/100000)⟩⟩, ⟨.polynomial 2, [80, 75, 8, 27, 43], ⟨28, true, (28951/250000)⟩⟩, ⟨.polynomial 3, [79, 74, 28, 8, 43], ⟨36, true, (1093/10000)⟩⟩, ⟨.polynomial 5, [82, 28, 80, 74, 42], ⟨38, true, (98967/1000000)⟩⟩, ⟨.polynomial 46, [24, 29, 75, 65, 43], ⟨138, true, (26039/250000)⟩⟩, ⟨.polynomial 47, [69, 0, 67, 66, 38], ⟨358, true, (107359/1000000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (107359/1000000)⟩, ⟨138, true, (26039/250000)⟩, ⟨38, true, (98967/1000000)⟩, ⟨36, true, (1093/10000)⟩, ⟨28, true, (28951/250000)⟩, ⟨149, true, (30819/100000)⟩, ⟨139, true, (18897/50000)⟩, ⟨137, true, (151537/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [27, 61, 10, 68, 38], ⟨248, true, (4249/31250)⟩⟩, ⟨.polynomial 49, [69, 61, 10, 62, 39], ⟨489, true, (26563/200000)⟩⟩, ⟨.polynomial 10, [86, 7, 81, 78, 45], ⟨14, true, (130997/1000000)⟩⟩, ⟨.polynomial 14, [56, 5, 67, 83, 11, 81, 49], ⟨356, true, (139913/1000000)⟩⟩, ⟨.polynomial 51, [3, 68, 2, 25, 78, 22, 46], ⟨346, true, (108593/1000000)⟩⟩, ⟨.polynomial 20, [5, 21, 85, 70, 7, 59, 53], ⟨678, true, (100067/1000000)⟩⟩, ⟨.polynomial 54, [9, 22, 71], ⟨37, true, (166179/500000)⟩⟩, ⟨.polynomial 22, [28, 80, 3], ⟨235, true, (35833/100000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (35833/100000)⟩, ⟨37, true, (166179/500000)⟩, ⟨678, true, (100067/1000000)⟩, ⟨346, true, (108593/1000000)⟩, ⟨356, true, (139913/1000000)⟩, ⟨14, true, (130997/1000000)⟩, ⟨489, true, (26563/200000)⟩, ⟨248, true, (4249/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [19, 44], ⟨234, true, (1621/12500)⟩⟩, ⟨.polynomial 53, [0], ⟨123, true, (1621/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [60, 82, 91, 27, 14, 57], ⟨78, false, (312307/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 83, 92, 28, 94, 3], ⟨357, true, (28367/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 7, 94, 15, 27, 19, 71], ⟨167, true, (117139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 9, 25, 16, 92, 19, 68], ⟨169, true, (195747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 2, 95, 7, 93, 20, 69], ⟨179, true, (123233/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 9, 93, 31, 100, 26, 92], ⟨236, true, (1569/12500)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (1569/12500)⟩, ⟨179, true, (123233/1000000)⟩, ⟨169, true, (195747/1000000)⟩, ⟨167, true, (117139/1000000)⟩, ⟨357, true, (28367/200000)⟩, ⟨78, false, (312307/500000)⟩, ⟨123, true, (1621/12500)⟩, ⟨234, true, (1621/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (1569/12500)⟩, ⟨179, true, (123233/1000000)⟩, ⟨169, true, (195747/1000000)⟩, ⟨167, true, (117139/1000000)⟩, ⟨357, true, (28367/200000)⟩, ⟨123, true, (1621/12500)⟩, ⟨14, true, (130997/1000000)⟩, ⟨358, true, (107359/1000000)⟩, ⟨38, true, (98967/1000000)⟩, ⟨137, true, (151537/500000)⟩, ⟨245, true, (158981/500000)⟩, ⟨56, true, (158029/500000)⟩, ⟨25, true, (186849/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (24337/40000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 13, 16, 18, 23, 26, 28, 29, 45, 49, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 75, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [16, 37, 42, 0, 10, 41, 34], ⟨456, true, (132049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [22, 0, 45, 47, 56, 7, 14], ⟨16, true, (100157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [21, 33, 11, 6, 58, 14, 57], ⟨27, true, (190059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 34, 36, 37, 56, 14, 1], ⟨67, true, (130197/1000000)⟩⟩, ⟨.polynomial 31, [1, 56, 47], ⟨25, true, (376059/1000000)⟩⟩, ⟨.polynomial 32, [57, 1, 34], ⟨56, true, (316197/1000000)⟩⟩, ⟨.polynomial 34, [6, 48, 43], ⟨237, true, (1947/6250)⟩⟩, ⟨.polynomial 36, [53, 51, 6], ⟨245, true, (318049/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (318049/1000000)⟩, ⟨237, true, (1947/6250)⟩, ⟨56, true, (316197/1000000)⟩, ⟨25, true, (376059/1000000)⟩, ⟨67, true, (130197/1000000)⟩, ⟨27, true, (190059/1000000)⟩, ⟨16, true, (100157/1000000)⟩, ⟨456, true, (132049/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [12, 43, 35], ⟨359, true, (65567/200000)⟩⟩, ⟨.polynomial 41, [47, 46, 12], ⟨137, true, (303139/1000000)⟩⟩, ⟨.polynomial 42, [48, 46, 12], ⟨139, true, (381747/1000000)⟩⟩, ⟨.polynomial 43, [44, 43, 12], ⟨149, true, (309233/1000000)⟩⟩, ⟨.polynomial 2, [68, 63, 7, 20, 37], ⟨28, true, (58049/500000)⟩⟩, ⟨.polynomial 3, [67, 62, 21, 7, 37], ⟨36, true, (109339/1000000)⟩⟩, ⟨.polynomial 5, [70, 21, 68, 62, 36], ⟨38, true, (49487/500000)⟩⟩, ⟨.polynomial 46, [20, 22, 63, 54, 37], ⟨138, true, (104203/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (104203/1000000)⟩, ⟨38, true, (49487/500000)⟩, ⟨36, true, (109339/1000000)⟩, ⟨28, true, (58049/500000)⟩, ⟨149, true, (309233/1000000)⟩, ⟨139, true, (381747/1000000)⟩, ⟨137, true, (303139/1000000)⟩, ⟨359, true, (65567/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [57, 0, 56, 55, 33], ⟨358, true, (107367/1000000)⟩⟩, ⟨.polynomial 10, [72, 5, 67, 64, 37], ⟨14, true, (8199/62500)⟩⟩, ⟨.polynomial 14, [46, 3, 54, 69, 9, 67, 41], ⟨356, true, (69963/500000)⟩⟩, ⟨.polynomial 20, [2, 15, 70, 56, 4, 48, 44], ⟨678, true, (50043/500000)⟩⟩, ⟨.polynomial 54, [6, 16, 57], ⟨37, true, (41567/125000)⟩⟩, ⟨.polynomial 22, [21, 65, 2], ⟨235, true, (179223/500000)⟩⟩, ⟨.polynomial 52, [15, 37], ⟨234, true, (129723/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨123, true, (129723/1000000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (129723/1000000)⟩, ⟨234, true, (129723/1000000)⟩, ⟨235, true, (179223/500000)⟩, ⟨37, true, (41567/125000)⟩, ⟨678, true, (50043/500000)⟩, ⟨356, true, (69963/500000)⟩, ⟨14, true, (8199/62500)⟩, ⟨358, true, (107367/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [50, 67, 76, 21, 11, 48], ⟨78, false, (312287/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 68, 77, 22, 79, 3], ⟨357, true, (141851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 7, 20, 12, 76, 15, 56], ⟨169, true, (98583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 1, 79, 6, 77, 16, 57], ⟨179, true, (123637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 8, 77, 24, 84, 21, 76], ⟨236, true, (125537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [45, 66, 71, 0, 21, 70, 63], ⟨456, true, (66031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 0, 74, 76, 85, 12, 43], ⟨16, true, (100183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 62, 21, 5, 87, 26, 86], ⟨27, true, (190897/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (190897/1000000)⟩, ⟨16, true, (100183/1000000)⟩, ⟨456, true, (66031/500000)⟩, ⟨236, true, (125537/1000000)⟩, ⟨179, true, (123637/1000000)⟩, ⟨169, true, (98583/500000)⟩, ⟨357, true, (141851/1000000)⟩, ⟨78, false, (312287/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨27, true, (190897/1000000)⟩, ⟨16, true, (100183/1000000)⟩, ⟨456, true, (66031/500000)⟩, ⟨236, true, (125537/1000000)⟩, ⟨179, true, (123637/1000000)⟩, ⟨169, true, (98583/500000)⟩, ⟨357, true, (141851/1000000)⟩, ⟨123, true, (129723/1000000)⟩, ⟨356, true, (69963/500000)⟩, ⟨358, true, (107367/1000000)⟩, ⟨38, true, (49487/500000)⟩, ⟨56, true, (316197/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 13, 15, 17, 26, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [16, 28, 30, 31, 50, 11, 1], ⟨67, true, (130223/1000000)⟩⟩, ⟨.polynomial 31, [1, 50, 41], ⟨25, true, (376897/1000000)⟩⟩, ⟨.polynomial 32, [51, 1, 28], ⟨56, true, (316223/1000000)⟩⟩, ⟨.polynomial 33, [6, 44, 11], ⟨235, true, (358463/1000000)⟩⟩, ⟨.polynomial 34, [7, 43, 38], ⟨237, true, (311537/1000000)⟩⟩, ⟨.polynomial 36, [48, 46, 7], ⟨245, true, (159031/500000)⟩⟩, ⟨.polynomial 40, [12, 38, 30], ⟨359, true, (327851/1000000)⟩⟩, ⟨.polynomial 42, [42, 40, 12], ⟨139, true, (191583/500000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (191583/500000)⟩, ⟨359, true, (327851/1000000)⟩, ⟨245, true, (159031/500000)⟩, ⟨237, true, (311537/1000000)⟩, ⟨235, true, (358463/1000000)⟩, ⟨56, true, (316223/1000000)⟩, ⟨25, true, (376897/1000000)⟩, ⟨67, true, (130223/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 43, [38, 37, 12], ⟨149, true, (309637/1000000)⟩⟩, ⟨.polynomial 2, [62, 57, 7, 19, 31], ⟨28, true, (23239/200000)⟩⟩, ⟨.polynomial 3, [61, 56, 20, 7, 31], ⟨36, true, (3417/31250)⟩⟩, ⟨.polynomial 5, [64, 20, 62, 56, 30], ⟨38, true, (3959/40000)⟩⟩, ⟨.polynomial 46, [19, 21, 57, 48, 31], ⟨138, true, (104211/1000000)⟩⟩, ⟨.polynomial 47, [51, 0, 50, 49, 28], ⟨358, true, (13421/125000)⟩⟩, ⟨.polynomial 8, [65, 54, 63, 10, 37], ⟨357, true, (141853/1000000)⟩⟩, ⟨.polynomial 10, [67, 6, 62, 59, 32], ⟨14, true, (16407/125000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (16407/125000)⟩, ⟨357, true, (141853/1000000)⟩, ⟨358, true, (13421/125000)⟩, ⟨138, true, (104211/1000000)⟩, ⟨38, true, (3959/40000)⟩, ⟨36, true, (3417/31250)⟩, ⟨28, true, (23239/200000)⟩, ⟨149, true, (309637/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [41, 4, 49, 64, 9, 62, 36], ⟨356, true, (17491/125000)⟩⟩, ⟨.polynomial 20, [3, 16, 65, 51, 5, 43, 39], ⟨678, true, (10009/100000)⟩⟩, ⟨.polynomial 54, [7, 17, 52], ⟨37, true, (332567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [42, 59, 68, 19, 9, 40], ⟨78, false, (624561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [42, 3, 17, 9, 67, 12, 47], ⟨169, true, (98843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 6, 70, 2, 68, 13, 48], ⟨179, true, (123787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 4, 68, 21, 75, 17, 67], ⟨236, true, (125541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [37, 57, 62, 0, 17, 61, 54], ⟨456, true, (4127/31250)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (4127/31250)⟩, ⟨236, true, (125541/1000000)⟩, ⟨179, true, (123787/1000000)⟩, ⟨169, true, (98843/500000)⟩, ⟨78, false, (624561/1000000)⟩, ⟨37, true, (332567/1000000)⟩, ⟨678, true, (10009/100000)⟩, ⟨356, true, (17491/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨456, true, (4127/31250)⟩, ⟨236, true, (125541/1000000)⟩, ⟨179, true, (123787/1000000)⟩, ⟨169, true, (98843/500000)⟩, ⟨356, true, (17491/125000)⟩, ⟨14, true, (16407/125000)⟩, ⟨38, true, (3959/40000)⟩, ⟨56, true, (316223/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 7, 8, 12, 21, 36, 37, 40, 41, 42, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 59, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [12, 0, 26, 28, 35, 5, 8], ⟨16, true, (3131/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [11, 19, 21, 22, 34, 8, 0], ⟨67, true, (130229/1000000)⟩⟩, ⟨.polynomial 32, [34, 0, 18], ⟨56, true, (316229/1000000)⟩⟩, ⟨.polynomial 33, [4, 29, 7], ⟨235, true, (358469/1000000)⟩⟩, ⟨.polynomial 42, [28, 26, 7], ⟨139, true, (191843/500000)⟩⟩, ⟨.polynomial 43, [25, 24, 7], ⟨149, true, (309787/1000000)⟩⟩, ⟨.polynomial 3, [40, 36, 12, 3, 19], ⟨36, true, (21869/200000)⟩⟩, ⟨.polynomial 8, [41, 32, 39, 3, 22], ⟨357, true, (70927/500000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (70927/500000)⟩, ⟨36, true, (21869/200000)⟩, ⟨149, true, (309787/1000000)⟩, ⟨139, true, (191843/500000)⟩, ⟨235, true, (358469/1000000)⟩, ⟨56, true, (316229/1000000)⟩, ⟨67, true, (130229/1000000)⟩, ⟨16, true, (3131/31250)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 10, [43, 2, 39, 37, 19], ⟨14, true, (131283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [23, 13, 6, 2, 40, 4, 26], ⟨169, true, (49469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [22, 10, 36, 38, 45, 1, 18], ⟨16, true, (25049/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 29, 31, 32, 44, 8, 0], ⟨67, true, (130231/1000000)⟩⟩, ⟨.polynomial 55, [5, 0, 35], ⟨37, true, (10393/31250)⟩⟩, ⟨.polynomial 32, [45, 1, 29], ⟨56, true, (316231/1000000)⟩⟩, ⟨.polynomial 42, [38, 36, 4], ⟨139, true, (95969/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [29, 19, 1, 8, 46, 0, 32], ⟨169, true, (39589/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (39589/200000)⟩, ⟨139, true, (95969/250000)⟩, ⟨56, true, (316231/1000000)⟩, ⟨37, true, (10393/31250)⟩, ⟨67, true, (130231/1000000)⟩, ⟨16, true, (25049/250000)⟩, ⟨169, true, (49469/250000)⟩, ⟨14, true, (131283/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, true, (39589/200000)⟩, ⟨37, true, (10393/31250)⟩, ⟨357, true, (70927/500000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 3, 8, 25, 30, 33, 35, 36, 38, 40, 43, 47, 48] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [9, 8, 0], ⟨139, true, (76789/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [5, 3, 13, 2, 12, 0, 6], ⟨179, true, (12387/100000)⟩⟩, ⟨.polynomial 43, [9, 8, 0], ⟨149, true, (30987/100000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (30987/100000)⟩, ⟨179, true, (12387/100000)⟩, ⟨139, true, (76789/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-30987/100000),[])]
def factor2 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-122851/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (30987/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((30987/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (122851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((122851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(259013/500000)), ((240987/500000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((214407/1000000),(730983/1000000)), ((258709/500000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((45893/62500),1)]

def cutGroup0 : List Cut := [⟨0,13,true,(722457/1000000)⟩, ⟨1,13,true,(45893/62500)⟩, ⟨2,8,true,(214407/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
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
  exact coordinate_bounds p hbox hs hstate31


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmm
