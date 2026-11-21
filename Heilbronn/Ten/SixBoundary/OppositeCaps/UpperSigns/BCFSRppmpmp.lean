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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmpm

/-! The scalar contradiction of the BC/FS route Rppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmp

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,4,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-442239527/2500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7896394745593/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((20714972463/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-272524439/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1609419764179/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6552319038269/86281250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-132100533/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((59299660335633/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-92980001443/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (1,8,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨25, false, (41768214389971/62750000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (16939608059/125000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (568309/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (12441898589133/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((12441898589133/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (69635551/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((69635551/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25786709301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25786709301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41768214389971/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41768214389971/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (16939608059/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-16939608059/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (5713790699/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-5713790699/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (568309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-568309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(-1,[14, 367]), (-1,[147, 36]), (1,[17, 346]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [[(-1,[34, 457]), (1,[45, 347]), (-1,[47, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(1,[46]), (-1,[68]), (-1,[48]), (1,[468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 23, 16], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [4, 24, 14], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [42, 36, 41, 40, 13], ⟨13, true, (118383/1000000)⟩⟩, ⟨.polynomial 3, [29, 24, 28, 27, 5], ⟨356, true, (147653/1000000)⟩⟩, ⟨.polynomial 4, [30, 20, 27, 23, 8], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [41, 0, 38, 28, 3], ⟨17, true, (14237/125000)⟩⟩, ⟨.polynomial 6, [34, 39, 22, 44, 29, 41, 12], ⟨347, true, (31819/125000)⟩⟩, ⟨.polynomial 6, [35, 40, 23, 45, 30, 42, 6], ⟨15, true, (333009/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (333009/1000000)⟩, ⟨347, true, (31819/125000)⟩, ⟨17, true, (14237/125000)⟩, ⟨157, true, (2259/20000)⟩, ⟨356, true, (147653/1000000)⟩, ⟨13, true, (118383/1000000)⟩, ⟨357, false, (100899/200000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [36, 38, 23, 45, 35, 40, 9], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 8, [38, 3, 28, 45, 37, 42, 12], ⟨47, true, (128999/1000000)⟩⟩, ⟨.polynomial 9, [25, 46, 32, 0, 37, 4, 14], ⟨78, true, (35489/250000)⟩⟩, ⟨.polynomial 10, [35, 0, 32, 42, 34, 41, 19], ⟨167, true, (93269/1000000)⟩⟩, ⟨.polynomial 11, [47, 35, 30, 9, 45, 40, 15], ⟨47, true, (28787/200000)⟩⟩, ⟨.polynomial 12, [51, 29, 46, 41, 49, 32, 20], ⟨357, true, (201667/1000000)⟩⟩, ⟨.polynomial 12, [52, 30, 47, 42, 50, 33, 12], ⟨14, true, (300999/1000000)⟩⟩, ⟨.polynomial 13, [10, 42, 38, 32, 1, 30, 18], ⟨478, true, (105781/1000000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (105781/1000000)⟩, ⟨14, true, (300999/1000000)⟩, ⟨357, true, (201667/1000000)⟩, ⟨47, true, (28787/200000)⟩, ⟨167, true, (93269/1000000)⟩, ⟨78, true, (35489/250000)⟩, ⟨47, true, (128999/1000000)⟩, ⟨46, true, (71839/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [31, 2, 38, 34, 43, 11, 20], ⟨578, true, (105781/1000000)⟩⟩, ⟨.polynomial 15, [45, 47, 2, 37, 14, 31, 27], ⟨168, true, (126487/1000000)⟩⟩, ⟨.polynomial 16, [5, 12, 34], ⟨14, true, (350831/1000000)⟩⟩, ⟨.polynomial 17, [43, 40, 7], ⟨137, true, (279269/1000000)⟩⟩, ⟨.polynomial 18, [44, 40, 2], ⟨138, true, (312487/1000000)⟩⟩, ⟨.polynomial 19, [37, 5, 33], ⟨148, true, (291781/1000000)⟩⟩, ⟨.polynomial 20, [17, 5, 34], ⟨158, true, (311731/1000000)⟩⟩, ⟨.polynomial 21, [15], ⟨13, true, (333009/1000000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (333009/1000000)⟩, ⟨158, true, (311731/1000000)⟩, ⟨148, true, (291781/1000000)⟩, ⟨138, true, (312487/1000000)⟩, ⟨137, true, (279269/1000000)⟩, ⟨14, true, (350831/1000000)⟩, ⟨168, true, (126487/1000000)⟩, ⟨578, true, (105781/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [32, 44, 54, 61, 59, 53, 41], ⟨456, true, (112927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [33, 45, 55, 62, 6, 53, 3], ⟨146, true, (369093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [34, 46, 56, 63, 18, 52, 3], ⟨156, true, (47421/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [35, 47, 57, 64, 21, 7, 39], ⟨167, true, (63861/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [34, 23, 22, 61, 19, 3, 2], ⟨467, true, (77143/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 45, 9, 22, 55, 48], ⟨157, true, (28247/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [33, 3, 54, 26, 68, 6], ⟨36, true, (58199/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [34, 4, 55, 27, 7, 23], ⟨16, true, (44867/250000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (44867/250000)⟩, ⟨36, true, (58199/500000)⟩, ⟨157, true, (28247/250000)⟩, ⟨467, true, (77143/500000)⟩, ⟨167, true, (63861/500000)⟩, ⟨156, true, (47421/125000)⟩, ⟨146, true, (369093/1000000)⟩, ⟨456, true, (112927/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [35, 2, 12, 18, 8, 24], ⟨17, true, (149031/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 3, 13, 19, 60, 50, 11], ⟨478, true, (8671/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [36, 6, 55, 58, 62, 27], ⟨346, true, (177963/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [37, 7, 56, 59, 61, 21], ⟨356, true, (168041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [38, 8, 57, 60, 63, 14, 2], ⟨468, true, (1111/8000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,6, false⟩, [37, 49, 3, 53, 28, 5, 67], ⟨67, true, (11519/100000)⟩⟩, ⟨.polynomial 22, [7, 29, 3], ⟨34, true, (438039/1000000)⟩⟩, ⟨.polynomial 23, [8, 1, 60], ⟨37, true, (81147/250000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (81147/250000)⟩, ⟨34, true, (438039/1000000)⟩, ⟨67, true, (11519/100000)⟩, ⟨468, true, (1111/8000)⟩, ⟨356, true, (168041/1000000)⟩, ⟨346, true, (177963/1000000)⟩, ⟨478, true, (8671/62500)⟩, ⟨17, true, (149031/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (81147/250000)⟩, ⟨34, true, (438039/1000000)⟩, ⟨468, true, (1111/8000)⟩, ⟨356, true, (168041/1000000)⟩, ⟨346, true, (177963/1000000)⟩, ⟨478, true, (8671/62500)⟩, ⟨17, true, (149031/1000000)⟩, ⟨467, true, (77143/500000)⟩, ⟨167, true, (63861/500000)⟩, ⟨456, true, (112927/1000000)⟩, ⟨13, true, (333009/1000000)⟩, ⟨138, true, (312487/1000000)⟩, ⟨47, true, (28787/200000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩, ⟨35, true, (568309/1000000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 11, 12, 15, 16, 19, 27, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 56, 57, 58, 59, 60, 61, 64, 66, 67, 68, 69, 70, 73, 75, 78] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [12, 6, 24], ⟨14, true, (192983/500000)⟩⟩, ⟨.polynomial 25, [31, 30, 9], ⟨137, true, (156861/500000)⟩⟩, ⟨.polynomial 26, [26, 9, 10], ⟨146, true, (11719/31250)⟩⟩, ⟨.polynomial 27, [27, 8, 26], ⟨148, true, (5074/15625)⟩⟩, ⟨.polynomial 28, [42, 34, 14, 7, 19], ⟨36, true, (7759/62500)⟩⟩, ⟨.polynomial 29, [39, 16, 37, 36, 21], ⟨358, true, (29417/250000)⟩⟩, ⟨.polynomial 30, [7, 2, 5, 38, 22], ⟨48, true, (203243/1000000)⟩⟩, ⟨.polynomial 31, [17, 4, 6, 37, 23], ⟨16, true, (18343/100000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (18343/100000)⟩, ⟨48, true, (203243/1000000)⟩, ⟨358, true, (29417/250000)⟩, ⟨36, true, (7759/62500)⟩, ⟨148, true, (5074/15625)⟩, ⟨146, true, (11719/31250)⟩, ⟨137, true, (156861/500000)⟩, ⟨14, true, (192983/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [18, 32, 7, 6, 24], ⟨17, true, (173481/1000000)⟩⟩, ⟨.polynomial 33, [19, 5, 8, 20, 25], ⟨18, true, (130491/500000)⟩⟩, ⟨.polynomial 4, [41, 34, 8, 37, 26], ⟨157, true, (58921/500000)⟩⟩, ⟨.polynomial 7, [44, 46, 7, 6, 43, 3, 24], ⟨46, true, (11043/62500)⟩⟩, ⟨.polynomial 9, [8, 12, 23, 24, 44, 3, 28], ⟨78, true, (9499/50000)⟩⟩, ⟨.polynomial 10, [43, 0, 42, 3, 11, 48, 33], ⟨167, true, (128167/1000000)⟩⟩, ⟨.polynomial 11, [51, 12, 40, 24, 50, 47, 29], ⟨47, true, (173893/1000000)⟩⟩, ⟨.polynomial 34, [3, 13, 22, 25, 0, 45, 31], ⟨67, true, (14031/100000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (14031/100000)⟩, ⟨47, true, (173893/1000000)⟩, ⟨167, true, (128167/1000000)⟩, ⟨78, true, (9499/50000)⟩, ⟨46, true, (11043/62500)⟩, ⟨157, true, (58921/500000)⟩, ⟨18, true, (130491/500000)⟩, ⟨17, true, (173481/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [18, 26, 51, 49, 9, 46, 29], ⟨46, true, (46989/250000)⟩⟩, ⟨.polynomial 12, [55, 41, 53, 50, 17, 44, 36], ⟨357, true, (26143/125000)⟩⟩, ⟨.polynomial 15, [51, 53, 17, 46, 28, 20, 40], ⟨168, true, (35837/200000)⟩⟩, ⟨.polynomial 36, [14, 2, 23], ⟨34, true, (490063/1000000)⟩⟩, ⟨.polynomial 37, [15, 4, 49], ⟨37, true, (178727/500000)⟩⟩, ⟨.polynomial 38, [16, 56, 49], ⟨38, true, (4846/15625)⟩⟩, ⟨.polynomial 16, [7, 13, 46], ⟨14, true, (220187/500000)⟩⟩, ⟨.polynomial 39, [59, 14, 12], ⟨15, true, (384323/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (384323/1000000)⟩, ⟨14, true, (220187/500000)⟩, ⟨38, true, (4846/15625)⟩, ⟨37, true, (178727/500000)⟩, ⟨34, true, (490063/1000000)⟩, ⟨168, true, (35837/200000)⟩, ⟨357, true, (26143/125000)⟩, ⟨46, true, (46989/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [54, 53, 10], ⟨137, true, (314167/1000000)⟩⟩, ⟨.polynomial 18, [55, 53, 6], ⟨138, true, (73037/200000)⟩⟩, ⟨.polynomial 21, [2], ⟨13, true, (384323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [49, 31, 10, 22, 63, 9, 53], ⟨567, true, (119667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 56, 63, 23, 5, 61, 24], ⟨146, true, (406009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 57, 64, 24, 20, 4, 52], ⟨167, true, (71779/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 19, 21, 66, 10, 64, 63], ⟨347, true, (8417/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [49, 20, 22, 67, 9, 25, 5], ⟨378, true, (5841/31250)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (5841/31250)⟩, ⟨347, true, (8417/31250)⟩, ⟨167, true, (71779/500000)⟩, ⟨146, true, (406009/1000000)⟩, ⟨567, true, (119667/1000000)⟩, ⟨13, true, (384323/1000000)⟩, ⟨138, true, (73037/200000)⟩, ⟨137, true, (314167/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 21, 23, 68, 15, 41, 3], ⟨467, true, (83811/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [49, 57, 8, 2, 6, 10], ⟨17, true, (6207/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 58, 9, 3, 65, 61], ⟨157, true, (23581/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 0, 10, 17, 67, 60, 31], ⟨478, true, (29659/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [51, 1, 11, 18, 51], ⟨157, false, (11037/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [51, 7, 66, 67, 10, 16], ⟨36, true, (139169/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [52, 8, 67, 68, 71, 7], ⟨346, true, (90369/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [53, 9, 68, 69, 13, 7], ⟨368, true, (51791/500000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (51791/500000)⟩, ⟨346, true, (90369/500000)⟩, ⟨36, true, (139169/1000000)⟩, ⟨157, false, (11037/31250)⟩, ⟨478, true, (29659/200000)⟩, ⟨157, true, (23581/200000)⟩, ⟨17, true, (6207/31250)⟩, ⟨467, true, (83811/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (51791/500000)⟩, ⟨346, true, (90369/500000)⟩, ⟨36, true, (139169/1000000)⟩, ⟨157, false, (11037/31250)⟩, ⟨478, true, (29659/200000)⟩, ⟨157, true, (23581/200000)⟩, ⟨17, true, (6207/31250)⟩, ⟨467, true, (83811/500000)⟩, ⟨378, true, (5841/31250)⟩, ⟨167, true, (71779/500000)⟩, ⟨146, true, (406009/1000000)⟩, ⟨567, true, (119667/1000000)⟩, ⟨13, true, (384323/1000000)⟩, ⟨168, true, (35837/200000)⟩, ⟨46, true, (46989/250000)⟩, ⟨67, true, (14031/100000)⟩, ⟨47, true, (173893/1000000)⟩, ⟨148, true, (5074/15625)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 21, 23, 24, 25, 36, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [19, 9, 33, 34, 36, 17, 4], ⟨468, true, (146851/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [20, 10, 34, 35, 21, 4], ⟨156, false, (613869/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [0, 11, 13, 7, 32, 19, 1], ⟨478, true, (148517/1000000)⟩⟩, ⟨.polynomial 22, [5, 17, 4], ⟨34, true, (507863/1000000)⟩⟩, ⟨.polynomial 23, [6, 19, 37], ⟨37, true, (372479/1000000)⟩⟩, ⟨.polynomial 24, [21, 11, 34], ⟨14, true, (465517/1000000)⟩⟩, ⟨.polynomial 25, [40, 39, 15], ⟨137, true, (164779/500000)⟩⟩, ⟨.polynomial 40, [41, 7, 20], ⟨138, true, (375767/1000000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (375767/1000000)⟩, ⟨137, true, (164779/500000)⟩, ⟨14, true, (465517/1000000)⟩, ⟨37, true, (372479/1000000)⟩, ⟨34, true, (507863/1000000)⟩, ⟨478, true, (148517/1000000)⟩, ⟨156, false, (613869/1000000)⟩, ⟨468, true, (146851/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [37, 5, 36], ⟨148, true, (334517/1000000)⟩⟩, ⟨.polynomial 41, [21, 42, 4, 43, 28], ⟨36, true, (35497/250000)⟩⟩, ⟨.polynomial 29, [48, 2, 46, 45, 31], ⟨358, true, (25317/200000)⟩⟩, ⟨.polynomial 42, [45, 19, 3, 44, 30], ⟨368, true, (105567/1000000)⟩⟩, ⟨.polynomial 30, [8, 3, 6, 48, 33], ⟨48, true, (243221/1000000)⟩⟩, ⟨.polynomial 31, [25, 23, 7, 47, 34], ⟨16, true, (227419/1000000)⟩⟩, ⟨.polynomial 32, [26, 43, 8, 7, 35], ⟨17, true, (21581/100000)⟩⟩, ⟨.polynomial 33, [27, 6, 9, 7, 36], ⟨18, true, (86563/250000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (86563/250000)⟩, ⟨17, true, (21581/100000)⟩, ⟨16, true, (227419/1000000)⟩, ⟨48, true, (243221/1000000)⟩, ⟨368, true, (105567/1000000)⟩, ⟨358, true, (25317/200000)⟩, ⟨36, true, (35497/250000)⟩, ⟨148, true, (334517/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [51, 45, 9, 48, 37], ⟨157, true, (60037/500000)⟩⟩, ⟨.polynomial 7, [54, 56, 8, 7, 53, 3, 35], ⟨46, true, (48257/250000)⟩⟩, ⟨.polynomial 9, [9, 13, 10, 34, 54, 3, 39], ⟨78, true, (239607/1000000)⟩⟩, ⟨.polynomial 10, [53, 0, 52, 3, 12, 58, 44], ⟨167, true, (153431/1000000)⟩⟩, ⟨.polynomial 11, [61, 13, 51, 32, 60, 57, 40], ⟨47, true, (36523/200000)⟩⟩, ⟨.polynomial 34, [3, 14, 28, 33, 0, 55, 42], ⟨67, true, (41363/250000)⟩⟩, ⟨.polynomial 35, [21, 34, 61, 59, 9, 56, 40], ⟨46, true, (41623/200000)⟩⟩, ⟨.polynomial 15, [60, 62, 17, 11, 35, 22, 50], ⟨168, true, (207819/1000000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (207819/1000000)⟩, ⟨46, true, (41623/200000)⟩, ⟨67, true, (41363/250000)⟩, ⟨47, true, (36523/200000)⟩, ⟨167, true, (153431/1000000)⟩, ⟨78, true, (239607/1000000)⟩, ⟨46, true, (48257/250000)⟩, ⟨157, true, (60037/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [14, 1, 25], ⟨34, true, (530841/1000000)⟩⟩, ⟨.polynomial 37, [15, 3, 58], ⟨37, true, (10011/25000)⟩⟩, ⟨.polynomial 38, [16, 65, 14], ⟨38, true, (68111/200000)⟩⟩, ⟨.polynomial 16, [6, 12, 56], ⟨14, true, (19657/40000)⟩⟩, ⟨.polynomial 39, [68, 13, 11], ⟨15, true, (107221/250000)⟩⟩, ⟨.polynomial 17, [63, 62, 9], ⟨137, true, (339431/1000000)⟩⟩, ⟨.polynomial 18, [64, 18, 6], ⟨138, true, (203193/500000)⟩⟩, ⟨.polynomial 21, [2], ⟨13, true, (107221/250000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (107221/250000)⟩, ⟨138, true, (203193/500000)⟩, ⟨137, true, (339431/1000000)⟩, ⟨15, true, (107221/250000)⟩, ⟨14, true, (19657/40000)⟩, ⟨38, true, (68111/200000)⟩, ⟨37, true, (10011/25000)⟩, ⟨34, true, (530841/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨13, true, (107221/250000)⟩, ⟨138, true, (203193/500000)⟩, ⟨137, true, (339431/1000000)⟩, ⟨14, true, (19657/40000)⟩, ⟨38, true, (68111/200000)⟩, ⟨37, true, (10011/25000)⟩, ⟨34, true, (530841/1000000)⟩, ⟨168, true, (207819/1000000)⟩, ⟨46, true, (41623/200000)⟩, ⟨67, true, (41363/250000)⟩, ⟨47, true, (36523/200000)⟩, ⟨157, true, (60037/500000)⟩, ⟨17, true, (21581/100000)⟩, ⟨48, true, (243221/1000000)⟩, ⟨368, true, (105567/1000000)⟩, ⟨358, true, (25317/200000)⟩, ⟨36, true, (35497/250000)⟩, ⟨148, true, (334517/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (12441898589133/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (5713790699/31500500000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 19, 20, 21, 22, 23, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [25, 14, 39, 16, 41, 38, 30], ⟨456, true, (114929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [26, 15, 40, 17, 4, 38, 18], ⟨146, true, (212311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [27, 16, 41, 18, 14, 4, 30], ⟨167, true, (157669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [26, 14, 15, 43, 9, 41, 40], ⟨347, true, (139001/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [27, 15, 16, 44, 8, 19, 5], ⟨378, true, (10247/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [28, 16, 17, 45, 13, 4, 3], ⟨467, true, (175521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [29, 17, 18, 46, 19, 36, 23], ⟨478, true, (77181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [28, 36, 9, 3, 7, 10], ⟨17, true, (47163/200000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (47163/200000)⟩, ⟨478, true, (77181/500000)⟩, ⟨467, true, (175521/1000000)⟩, ⟨378, true, (10247/50000)⟩, ⟨347, true, (139001/500000)⟩, ⟨167, true, (157669/1000000)⟩, ⟨146, true, (212311/500000)⟩, ⟨456, true, (114929/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [27, 5, 41, 42, 8, 13], ⟨36, true, (77797/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [28, 6, 42, 43, 46, 5], ⟨346, true, (182363/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [29, 7, 43, 44, 11, 5], ⟨368, true, (57347/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [30, 8, 44, 45, 47, 28, 4], ⟨468, true, (2341/15625)⟩⟩, ⟨.polynomial 22, [3, 20, 2], ⟨34, true, (68259/125000)⟩⟩, ⟨.polynomial 23, [4, 22, 46], ⟨37, true, (207023/500000)⟩⟩, ⟨.polynomial 24, [24, 6, 43], ⟨14, true, (51143/100000)⟩⟩, ⟨.polynomial 0, [11, 17, 44], ⟨134, true, (710433/1000000)⟩⟩]
def state15 : List Endpoint := [⟨134, true, (710433/1000000)⟩, ⟨14, true, (51143/100000)⟩, ⟨37, true, (207023/500000)⟩, ⟨34, true, (68259/125000)⟩, ⟨468, true, (2341/15625)⟩, ⟨368, true, (57347/500000)⟩, ⟨346, true, (182363/1000000)⟩, ⟨36, true, (77797/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [50, 49, 13], ⟨137, true, (343669/1000000)⟩⟩, ⟨.polynomial 40, [51, 6, 24], ⟨138, true, (415513/1000000)⟩⟩, ⟨.polynomial 26, [47, 12, 15], ⟨146, true, (42619/100000)⟩⟩, ⟨.polynomial 27, [48, 12, 47], ⟨148, true, (170181/500000)⟩⟩, ⟨.polynomial 41, [20, 53, 6, 54, 39], ⟨36, true, (158147/1000000)⟩⟩, ⟨.polynomial 29, [59, 3, 57, 56, 42], ⟨358, true, (66093/500000)⟩⟩, ⟨.polynomial 42, [56, 17, 4, 55, 41], ⟨368, true, (58203/500000)⟩⟩, ⟨.polynomial 30, [10, 3, 8, 59, 44], ⟨48, true, (66579/250000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (66579/250000)⟩, ⟨368, true, (58203/500000)⟩, ⟨358, true, (66093/500000)⟩, ⟨36, true, (158147/1000000)⟩, ⟨148, true, (170181/500000)⟩, ⟨146, true, (42619/100000)⟩, ⟨138, true, (415513/1000000)⟩, ⟨137, true, (343669/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [24, 5, 9, 58, 45], ⟨16, true, (262807/1000000)⟩⟩, ⟨.polynomial 32, [25, 54, 10, 8, 46], ⟨17, true, (49207/200000)⟩⟩, ⟨.polynomial 33, [26, 6, 11, 8, 47], ⟨18, true, (204497/500000)⟩⟩, ⟨.polynomial 4, [62, 56, 10, 59, 48], ⟨157, true, (61031/500000)⟩⟩, ⟨.polynomial 7, [12, 67, 8, 7, 64, 3, 46], ⟨46, true, (104593/500000)⟩⟩, ⟨.polynomial 9, [9, 15, 11, 39, 65, 3, 50], ⟨78, true, (273459/1000000)⟩⟩, ⟨.polynomial 10, [64, 0, 63, 3, 13, 69, 55], ⟨167, true, (85993/500000)⟩⟩, ⟨.polynomial 11, [72, 14, 62, 31, 71, 15, 51], ⟨47, true, (192007/1000000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (192007/1000000)⟩, ⟨167, true, (85993/500000)⟩, ⟨78, true, (273459/1000000)⟩, ⟨46, true, (104593/500000)⟩, ⟨157, true, (61031/500000)⟩, ⟨18, true, (204497/500000)⟩, ⟨17, true, (49207/200000)⟩, ⟨16, true, (262807/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨47, true, (192007/1000000)⟩, ⟨167, true, (85993/500000)⟩, ⟨46, true, (104593/500000)⟩, ⟨157, true, (61031/500000)⟩, ⟨17, true, (49207/200000)⟩, ⟨48, true, (66579/250000)⟩, ⟨368, true, (58203/500000)⟩, ⟨358, true, (66093/500000)⟩, ⟨36, true, (158147/1000000)⟩, ⟨148, true, (170181/500000)⟩, ⟨137, true, (343669/1000000)⟩, ⟨134, true, (710433/1000000)⟩, ⟨14, true, (51143/100000)⟩, ⟨34, true, (68259/125000)⟩, ⟨468, true, (2341/15625)⟩, ⟨478, true, (77181/500000)⟩, ⟨467, true, (175521/1000000)⟩, ⟨347, true, (139001/500000)⟩, ⟨13, true, (107221/250000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 15, 16, 17, 19, 20, 25, 26, 28, 32, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [2, 10, 16, 18, 0, 34, 21], ⟨67, true, (188279/1000000)⟩⟩, ⟨.polynomial 35, [15, 19, 38, 12, 6, 35, 20], ⟨46, true, (8991/40000)⟩⟩, ⟨.polynomial 43, [14, 35, 31, 10, 2, 36, 24], ⟨346, true, (4803/25000)⟩⟩, ⟨.polynomial 44, [16, 6, 14, 41, 21, 34, 27], ⟨357, true, (114617/500000)⟩⟩, ⟨.polynomial 15, [15, 41, 16, 10, 22, 18, 31], ⟨168, true, (23193/100000)⟩⟩, ⟨.polynomial 36, [13, 3, 2], ⟨34, true, (287521/500000)⟩⟩, ⟨.polynomial 37, [14, 5, 39], ⟨37, true, (219713/500000)⟩⟩, ⟨.polynomial 38, [15, 44, 13], ⟨38, true, (367553/1000000)⟩⟩]
def state18 : List Endpoint := [⟨38, true, (367553/1000000)⟩, ⟨37, true, (219713/500000)⟩, ⟨34, true, (287521/500000)⟩, ⟨168, true, (23193/100000)⟩, ⟨357, true, (114617/500000)⟩, ⟨346, true, (4803/25000)⟩, ⟨46, true, (8991/40000)⟩, ⟨67, true, (188279/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 16, [8, 12, 37], ⟨14, true, (265521/500000)⟩⟩, ⟨.polynomial 39, [47, 13, 12], ⟨15, true, (461097/1000000)⟩⟩, ⟨.polynomial 45, [27, 20, 39], ⟨134, true, (714671/1000000)⟩⟩, ⟨.polynomial 46, [7, 21, 14], ⟨135, true, (138993/200000)⟩⟩, ⟨.polynomial 17, [46, 45, 13], ⟨137, true, (178993/500000)⟩⟩, ⟨.polynomial 18, [47, 19, 8], ⟨138, true, (55167/125000)⟩⟩, ⟨.polynomial 21, [4], ⟨13, true, (461097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 21, 52, 23, 15, 32, 30], ⟨467, true, (91491/500000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (91491/500000)⟩, ⟨13, true, (461097/1000000)⟩, ⟨138, true, (55167/125000)⟩, ⟨137, true, (178993/500000)⟩, ⟨135, true, (138993/200000)⟩, ⟨134, true, (714671/1000000)⟩, ⟨15, true, (461097/1000000)⟩, ⟨14, true, (265521/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [40, 45, 20, 16, 1, 37], ⟨137, false, (487791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 20, 21, 55, 11, 53, 6], ⟨347, true, (290317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [41, 21, 22, 56, 10, 25, 4], ⟨378, true, (109639/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [42, 22, 23, 57, 24, 49, 28], ⟨478, true, (15991/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 49, 7, 2, 5, 11], ⟨17, true, (265817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [42, 50, 8, 3, 42], ⟨347, false, (425509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 51, 9, 4, 10, 54], ⟨157, true, (62091/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [6, 24, 56, 57, 8, 16], ⟨36, true, (171689/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (171689/1000000)⟩, ⟨157, true, (62091/500000)⟩, ⟨347, false, (425509/1000000)⟩, ⟨17, true, (265817/1000000)⟩, ⟨478, true, (15991/100000)⟩, ⟨378, true, (109639/500000)⟩, ⟨347, true, (290317/1000000)⟩, ⟨137, false, (487791/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [7, 25, 57, 58, 51, 15, 24], ⟨46, false, (184307/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [8, 26, 58, 59, 11, 6], ⟨368, true, (125949/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 27, 59, 60, 61, 35, 6], ⟨468, true, (152917/1000000)⟩⟩, ⟨.polynomial 22, [3, 25, 24], ⟨34, true, (73573/125000)⟩⟩, ⟨.polynomial 23, [4, 27, 61], ⟨37, true, (56621/125000)⟩⟩, ⟨.polynomial 24, [29, 8, 58], ⟨14, true, (68853/125000)⟩⟩, ⟨.polynomial 0, [12, 17, 59], ⟨134, true, (741303/1000000)⟩⟩, ⟨.polynomial 1, [27, 18, 8], ⟨135, true, (355701/500000)⟩⟩]
def state21 : List Endpoint := [⟨135, true, (355701/500000)⟩, ⟨134, true, (741303/1000000)⟩, ⟨14, true, (68853/125000)⟩, ⟨37, true, (56621/125000)⟩, ⟨34, true, (73573/125000)⟩, ⟨468, true, (152917/1000000)⟩, ⟨368, true, (125949/1000000)⟩, ⟨46, false, (184307/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨135, true, (355701/500000)⟩, ⟨134, true, (741303/1000000)⟩, ⟨14, true, (68853/125000)⟩, ⟨37, true, (56621/125000)⟩, ⟨34, true, (73573/125000)⟩, ⟨468, true, (152917/1000000)⟩, ⟨368, true, (125949/1000000)⟩, ⟨46, false, (184307/500000)⟩, ⟨347, false, (425509/1000000)⟩, ⟨478, true, (15991/100000)⟩, ⟨378, true, (109639/500000)⟩, ⟨137, false, (487791/1000000)⟩, ⟨467, true, (91491/500000)⟩, ⟨13, true, (461097/1000000)⟩, ⟨137, true, (178993/500000)⟩, ⟨168, true, (23193/100000)⟩, ⟨357, true, (114617/500000)⟩, ⟨47, true, (192007/1000000)⟩, ⟨167, true, (85993/500000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 15, 16, 17, 19, 27, 28, 32, 33, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [34, 6, 15], ⟨138, true, (450879/1000000)⟩⟩, ⟨.polynomial 26, [30, 13, 19], ⟨146, true, (13999/31250)⟩⟩, ⟨.polynomial 27, [31, 11, 30], ⟨148, true, (34591/100000)⟩⟩, ⟨.polynomial 41, [16, 36, 6, 37, 14], ⟨36, true, (174271/1000000)⟩⟩, ⟨.polynomial 29, [40, 3, 39, 4, 25], ⟨358, true, (27803/200000)⟩⟩, ⟨.polynomial 42, [39, 15, 4, 38, 16], ⟨368, true, (127769/1000000)⟩⟩, ⟨.polynomial 47, [10, 37, 23, 42, 14], ⟨45, true, (46093/250000)⟩⟩, ⟨.polynomial 30, [11, 4, 9, 42, 28], ⟨48, true, (29073/100000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (29073/100000)⟩, ⟨45, true, (46093/250000)⟩, ⟨368, true, (127769/1000000)⟩, ⟨358, true, (27803/200000)⟩, ⟨36, true, (174271/1000000)⟩, ⟨148, true, (34591/100000)⟩, ⟨146, true, (13999/31250)⟩, ⟨138, true, (450879/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [21, 6, 10, 42, 29], ⟨16, true, (294107/1000000)⟩⟩, ⟨.polynomial 32, [22, 38, 11, 23, 30], ⟨17, true, (273897/1000000)⟩⟩, ⟨.polynomial 33, [23, 7, 12, 9, 31], ⟨18, true, (465323/1000000)⟩⟩, ⟨.polynomial 48, [27, 40, 25, 42, 19], ⟨157, true, (128343/1000000)⟩⟩, ⟨.polynomial 7, [13, 49, 9, 8, 47, 3, 31], ⟨46, true, (5673/25000)⟩⟩, ⟨.polynomial 9, [10, 16, 12, 30, 48, 3, 34], ⟨78, true, (306597/1000000)⟩⟩, ⟨.polynomial 10, [48, 0, 47, 3, 28, 51, 39], ⟨167, true, (189381/1000000)⟩⟩, ⟨.polynomial 11, [8, 29, 46, 28, 53, 16, 35], ⟨47, true, (202883/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (202883/1000000)⟩, ⟨167, true, (189381/1000000)⟩, ⟨78, true, (306597/1000000)⟩, ⟨46, true, (5673/25000)⟩, ⟨157, true, (128343/1000000)⟩, ⟨18, true, (465323/1000000)⟩, ⟨17, true, (273897/1000000)⟩, ⟨16, true, (294107/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [3, 30, 28, 29, 0, 50, 37], ⟨67, true, (52617/250000)⟩⟩, ⟨.polynomial 35, [22, 30, 54, 18, 9, 51, 36], ⟨46, true, (241287/1000000)⟩⟩, ⟨.polynomial 35, [23, 31, 55, 19, 10, 52, 25], ⟨138, true, (451661/1000000)⟩⟩, ⟨.polynomial 35, [26, 38, 56, 20, 11, 53, 32], ⟨468, false, (85863/250000)⟩⟩, ⟨.polynomial 43, [22, 53, 49, 16, 4, 54, 42], ⟨346, true, (51731/250000)⟩⟩, ⟨.polynomial 44, [25, 9, 22, 59, 34, 52, 45], ⟨357, true, (248827/1000000)⟩⟩, ⟨.polynomial 14, [19, 0, 3, 53, 57, 10, 43], ⟨578, true, (159741/1000000)⟩⟩, ⟨.polynomial 15, [24, 60, 25, 17, 36, 28, 50], ⟨168, true, (128161/500000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (128161/500000)⟩, ⟨578, true, (159741/1000000)⟩, ⟨357, true, (248827/1000000)⟩, ⟨346, true, (51731/250000)⟩, ⟨468, false, (85863/250000)⟩, ⟨138, true, (451661/1000000)⟩, ⟨46, true, (241287/1000000)⟩, ⟨67, true, (52617/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [20, 6, 3], ⟨34, true, (311241/500000)⟩⟩, ⟨.polynomial 37, [21, 8, 58], ⟨37, true, (477739/1000000)⟩⟩, ⟨.polynomial 38, [22, 63, 20], ⟨38, true, (2469/6250)⟩⟩, ⟨.polynomial 16, [11, 17, 56], ⟨14, true, (28489/50000)⟩⟩, ⟨.polynomial 49, [35, 65, 8], ⟨48, false, (309533/500000)⟩⟩, ⟨.polynomial 39, [67, 19, 17], ⟨15, true, (12381/25000)⟩⟩, ⟨.polynomial 50, [9, 64, 28], ⟨134, true, (186973/250000)⟩⟩, ⟨.polynomial 46, [9, 45, 19], ⟨135, true, (183789/250000)⟩⟩]
def state25 : List Endpoint := [⟨135, true, (183789/250000)⟩, ⟨134, true, (186973/250000)⟩, ⟨15, true, (12381/25000)⟩, ⟨48, false, (309533/500000)⟩, ⟨14, true, (28489/50000)⟩, ⟨38, true, (2469/6250)⟩, ⟨37, true, (477739/1000000)⟩, ⟨34, true, (311241/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [66, 65, 17], ⟨137, true, (375381/1000000)⟩⟩, ⟨.polynomial 18, [67, 27, 9], ⟨138, true, (477091/1000000)⟩⟩, ⟨.polynomial 51, [63, 46, 19], ⟨146, true, (465363/1000000)⟩⟩, ⟨.polynomial 21, [5], ⟨13, true, (12381/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [62, 69, 19, 32, 0, 47], ⟨136, false, (187759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [62, 31, 74, 33, 30, 73, 67], ⟨456, true, (119153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [63, 32, 75, 34, 76, 16, 15], ⟨567, true, (140079/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [63, 68, 29, 23, 3, 60], ⟨137, false, (235457/500000)⟩⟩]
def state26 : List Endpoint := [⟨137, false, (235457/500000)⟩, ⟨567, true, (140079/1000000)⟩, ⟨456, true, (119153/1000000)⟩, ⟨136, false, (187759/1000000)⟩, ⟨13, true, (12381/25000)⟩, ⟨146, true, (465363/1000000)⟩, ⟨138, true, (477091/1000000)⟩, ⟨137, true, (375381/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨137, false, (235457/500000)⟩, ⟨567, true, (140079/1000000)⟩, ⟨456, true, (119153/1000000)⟩, ⟨136, false, (187759/1000000)⟩, ⟨13, true, (12381/25000)⟩, ⟨146, true, (465363/1000000)⟩, ⟨138, true, (477091/1000000)⟩, ⟨137, true, (375381/1000000)⟩, ⟨135, true, (183789/250000)⟩, ⟨134, true, (186973/250000)⟩, ⟨48, false, (309533/500000)⟩, ⟨14, true, (28489/50000)⟩, ⟨38, true, (2469/6250)⟩, ⟨37, true, (477739/1000000)⟩, ⟨34, true, (311241/500000)⟩, ⟨168, true, (128161/500000)⟩, ⟨357, true, (248827/1000000)⟩, ⟨46, true, (241287/1000000)⟩, ⟨67, true, (52617/250000)⟩, ⟨47, true, (202883/1000000)⟩, ⟨167, true, (189381/1000000)⟩, ⟨157, true, (128343/1000000)⟩, ⟨17, true, (273897/1000000)⟩, ⟨48, true, (29073/100000)⟩, ⟨358, true, (27803/200000)⟩, ⟨148, true, (34591/100000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨34, false, (25786709301/31500500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 22, 23, 24, 25, 28, 30, 32, 35, 37, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [30, 21, 22, 44, 14, 42, 9], ⟨347, true, (308521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [31, 22, 23, 45, 13, 25, 7], ⟨378, true, (5911/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [32, 23, 24, 46, 19, 4, 7], ⟨467, true, (23961/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [33, 24, 25, 47, 26, 39, 28], ⟨478, true, (10443/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, true⟩, [32, 39, 11, 3, 18, 35], ⟨47, false, (284559/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [33, 40, 12, 4, 9, 16], ⟨17, true, (29657/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [34, 41, 13, 5, 34], ⟨347, false, (204057/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [35, 42, 14, 6, 49, 34], ⟨357, false, (355219/1000000)⟩⟩]
def state27 : List Endpoint := [⟨357, false, (355219/1000000)⟩, ⟨347, false, (204057/500000)⟩, ⟨17, true, (29657/100000)⟩, ⟨47, false, (284559/1000000)⟩, ⟨478, true, (10443/62500)⟩, ⟨467, true, (23961/125000)⟩, ⟨378, true, (5911/25000)⟩, ⟨347, true, (308521/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [36, 43, 15, 7, 36], ⟨147, false, (192593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [37, 44, 16, 8, 17, 47], ⟨157, true, (130897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [37, 0, 17, 26, 37], ⟨157, false, (252287/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [11, 31, 50, 51, 15, 24], ⟨36, true, (192151/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [12, 32, 51, 52, 45, 23, 31], ⟨46, false, (10709/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 33, 52, 53, 22, 12], ⟨346, true, (208629/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [14, 34, 53, 54, 20, 12], ⟨368, true, (70457/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 35, 54, 55, 43, 6], ⟨146, false, (113667/200000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (113667/200000)⟩, ⟨368, true, (70457/500000)⟩, ⟨346, true, (208629/1000000)⟩, ⟨46, false, (10709/31250)⟩, ⟨36, true, (192151/1000000)⟩, ⟨157, false, (252287/1000000)⟩, ⟨157, true, (130897/1000000)⟩, ⟨147, false, (192593/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [16, 36, 55, 56, 57, 41, 12], ⟨468, true, (78789/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [17, 37, 56, 57, 44, 6], ⟨156, false, (145031/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [2, 38, 15, 53, 46, 21], ⟨137, false, (468169/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [1, 39, 20, 9, 55, 44, 2], ⟨478, true, (168639/1000000)⟩⟩, ⟨.polynomial 22, [8, 37, 6], ⟨34, true, (642067/1000000)⟩⟩, ⟨.polynomial 23, [9, 39, 60], ⟨37, true, (495619/1000000)⟩⟩, ⟨.polynomial 24, [41, 16, 57], ⟨14, true, (592453/1000000)⟩⟩, ⟨.polynomial 0, [22, 30, 58], ⟨134, true, (388451/500000)⟩⟩]
def state29 : List Endpoint := [⟨134, true, (388451/500000)⟩, ⟨14, true, (592453/1000000)⟩, ⟨37, true, (495619/1000000)⟩, ⟨34, true, (642067/1000000)⟩, ⟨478, true, (168639/1000000)⟩, ⟨137, false, (468169/1000000)⟩, ⟨156, false, (145031/250000)⟩, ⟨468, true, (78789/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨134, true, (388451/500000)⟩, ⟨14, true, (592453/1000000)⟩, ⟨37, true, (495619/1000000)⟩, ⟨34, true, (642067/1000000)⟩, ⟨478, true, (168639/1000000)⟩, ⟨137, false, (468169/1000000)⟩, ⟨468, true, (78789/500000)⟩, ⟨368, true, (70457/500000)⟩, ⟨46, false, (10709/31250)⟩, ⟨357, false, (355219/1000000)⟩, ⟨347, false, (204057/500000)⟩, ⟨47, false, (284559/1000000)⟩, ⟨467, true, (23961/125000)⟩, ⟨347, true, (308521/1000000)⟩, ⟨13, true, (12381/25000)⟩, ⟨137, true, (375381/1000000)⟩, ⟨48, false, (309533/500000)⟩, ⟨168, true, (128161/500000)⟩, ⟨47, true, (202883/1000000)⟩, ⟨167, true, (189381/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨17, false, (20936853/50200000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 7, 9, 11, 16, 17, 19, 21, 23, 28, 31, 34, 39, 43, 44, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [31, 7, 17], ⟨138, true, (122559/250000)⟩⟩, ⟨.polynomial 26, [28, 13, 20], ⟨146, true, (474069/1000000)⟩⟩, ⟨.polynomial 27, [29, 6, 28], ⟨148, true, (354639/1000000)⟩⟩, ⟨.polynomial 41, [17, 33, 5, 34, 8], ⟨36, true, (19683/100000)⟩⟩, ⟨.polynomial 52, [4, 34, 17, 35, 9], ⟨346, true, (43123/200000)⟩⟩, ⟨.polynomial 47, [8, 34, 23, 38, 15], ⟨45, true, (20771/100000)⟩⟩, ⟨.polynomial 53, [9, 34, 0, 38, 22], ⟨345, true, (63829/500000)⟩⟩, ⟨.polynomial 30, [10, 4, 8, 39, 29], ⟨48, true, (322649/1000000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (322649/1000000)⟩, ⟨345, true, (63829/500000)⟩, ⟨45, true, (20771/100000)⟩, ⟨346, true, (43123/200000)⟩, ⟨36, true, (19683/100000)⟩, ⟨148, true, (354639/1000000)⟩, ⟨146, true, (474069/1000000)⟩, ⟨138, true, (122559/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [22, 6, 9, 39, 30], ⟨16, true, (165361/500000)⟩⟩, ⟨.polynomial 33, [23, 6, 10, 8, 31], ⟨18, true, (531747/1000000)⟩⟩, ⟨.polynomial 54, [6, 16, 44, 5, 18], ⟨368, true, (74511/500000)⟩⟩, ⟨.polynomial 55, [13, 40, 46, 24, 20], ⟨47, true, (52633/250000)⟩⟩, ⟨.polynomial 55, [14, 41, 47, 25, 23], ⟨357, true, (26281/100000)⟩⟩, ⟨.polynomial 56, [15, 40, 1, 28, 23], ⟨17, true, (153293/500000)⟩⟩, ⟨.polynomial 48, [1, 41, 29, 43, 24], ⟨157, true, (145429/1000000)⟩⟩, ⟨.polynomial 7, [15, 49, 12, 11, 47, 6, 23], ⟨138, true, (100857/200000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (100857/200000)⟩, ⟨157, true, (145429/1000000)⟩, ⟨17, true, (153293/500000)⟩, ⟨357, true, (26281/100000)⟩, ⟨47, true, (52633/250000)⟩, ⟨368, true, (74511/500000)⟩, ⟨18, true, (531747/1000000)⟩, ⟨16, true, (165361/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 9, [13, 18, 0, 4, 48, 2, 38], ⟨78, true, (354191/1000000)⟩⟩, ⟨.polynomial 10, [48, 0, 47, 7, 32, 51, 42], ⟨167, true, (211407/1000000)⟩⟩, ⟨.polynomial 11, [12, 33, 47, 32, 53, 18, 39], ⟨47, true, (223937/1000000)⟩⟩, ⟨.polynomial 35, [25, 33, 53, 19, 11, 50, 39], ⟨46, true, (2613/10000)⟩⟩, ⟨.polynomial 43, [21, 50, 47, 16, 1, 51, 43], ⟨346, true, (56483/250000)⟩⟩, ⟨.polynomial 36, [17, 1, 0], ⟨34, true, (342031/500000)⟩⟩, ⟨.polynomial 16, [3, 8, 49], ⟨14, true, (623523/1000000)⟩⟩, ⟨.polynomial 39, [58, 9, 8], ⟨15, true, (109003/200000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (109003/200000)⟩, ⟨14, true, (623523/1000000)⟩, ⟨34, true, (342031/500000)⟩, ⟨346, true, (56483/250000)⟩, ⟨46, true, (2613/10000)⟩, ⟨47, true, (223937/1000000)⟩, ⟨167, true, (211407/1000000)⟩, ⟨78, true, (354191/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨15, true, (109003/200000)⟩, ⟨14, true, (623523/1000000)⟩, ⟨34, true, (342031/500000)⟩, ⟨346, true, (56483/250000)⟩, ⟨46, true, (2613/10000)⟩, ⟨167, true, (211407/1000000)⟩, ⟨157, true, (145429/1000000)⟩, ⟨17, true, (153293/500000)⟩, ⟨368, true, (74511/500000)⟩, ⟨345, true, (63829/500000)⟩, ⟨45, true, (20771/100000)⟩, ⟨36, true, (19683/100000)⟩, ⟨148, true, (354639/1000000)⟩, ⟨146, true, (474069/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (69635551/125500000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 6, 9, 10, 13, 17, 18, 20, 21, 22, 46, 48, 49, 51, 52, 54, 55, 58, 59] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [3, 20, 13], ⟨134, true, (793001/1000000)⟩⟩, ⟨.polynomial 17, [21, 20, 6], ⟨137, true, (397407/1000000)⟩⟩, ⟨.polynomial 21, [2], ⟨13, true, (109003/200000)⟩⟩, ⟨.polynomial 57, [12], ⟨135, false, (436171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [20, 12, 25, 15, 14, 13, 22], ⟨456, true, (129617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [21, 13, 26, 16, 6, 4, 17], ⟨146, true, (500327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [21, 12, 13, 28, 8, 15, 5], ⟨347, true, (21501/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [22, 13, 14, 29, 4, 3], ⟨137, false, (27319/62500)⟩⟩]
def state33 : List Endpoint := [⟨137, false, (27319/62500)⟩, ⟨347, true, (21501/62500)⟩, ⟨146, true, (500327/1000000)⟩, ⟨456, true, (129617/1000000)⟩, ⟨135, false, (436171/500000)⟩, ⟨13, true, (109003/200000)⟩, ⟨137, true, (397407/1000000)⟩, ⟨134, true, (793001/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [23, 14, 15, 30, 12, 3, 2], ⟨467, true, (21087/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [23, 26, 7, 2, 23], ⟨347, false, (48261/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [2, 15, 29, 30, 0, 27], ⟨467, false, (20201/100000)⟩⟩]
def state34 : List Endpoint := [⟨467, false, (20201/100000)⟩, ⟨347, false, (48261/125000)⟩, ⟨467, true, (21087/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact false_of_endpoints (index := areaIndex (4,6,7))
    (l := 2) (u := 0) (low := (21087/100000)) (high := (20201/100000))
    hstate34 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmpmp
