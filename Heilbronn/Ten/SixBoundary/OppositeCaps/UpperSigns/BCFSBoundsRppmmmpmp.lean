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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht4 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: tb12
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  exact ht14

def seeds : List Endpoint := [⟨149, false, (23253/50000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (15907728801649/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (15907728801649/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((15907728801649/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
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
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 61, 34], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 45, 42], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [11, 45, 27], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [8, 33, 28], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [66, 54, 63, 59, 16], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [70, 50, 69, 54, 23], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [50, 45, 48, 46, 14], ⟨269, true, (28871/250000)⟩⟩, ⟨.polynomial 7, [72, 39, 69, 53, 17], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨269, true, (28871/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 44, 54, 45, 9], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [44, 38, 42, 40, 11], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 10, [1, 35, 53, 47, 19], ⟨347, true, (232351/1000000)⟩⟩, ⟨.polynomial 11, [73, 32, 65, 1, 10], ⟨357, true, (27399/250000)⟩⟩, ⟨.polynomial 12, [76, 36, 64, 57, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [7, 38, 58, 43, 18], ⟨127, true, (58041/250000)⟩⟩, ⟨.polynomial 14, [74, 39, 71, 44, 10], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [7, 42, 68, 51, 28], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (27399/250000)⟩, ⟨347, true, (232351/1000000)⟩, ⟨356, true, (2993/25000)⟩, ⟨234, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 38, 3, 42, 22], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [38, 9, 46, 70, 5, 67, 28], ⟨356, true, (31733/250000)⟩⟩, ⟨.polynomial 18, [55, 58, 43, 66, 48, 62, 14], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [64, 48, 44, 67, 62, 50, 16], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 20, [60, 3, 39, 65, 13, 45, 18], ⟨279, true, (122187/1000000)⟩⟩, ⟨.polynomial 21, [3, 46, 42, 58, 50, 49, 19], ⟨357, true, (63601/500000)⟩⟩, ⟨.polynomial 22, [6, 73, 75, 51, 14, 43, 38], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [68, 42, 6, 63, 10, 46, 30], ⟨167, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (47159/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (63601/500000)⟩, ⟨279, true, (122187/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨356, true, (31733/250000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 0, 52, 53, 61, 45, 28], ⟨467, true, (100031/1000000)⟩⟩, ⟨.polynomial 25, [41, 79, 3], ⟨37, false, (656293/1000000)⟩⟩, ⟨.polynomial 26, [21, 77, 55], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 27, [84, 12, 52], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [79, 78, 5], ⟨78, true, (140159/500000)⟩⟩, ⟨.polynomial 29, [38, 73, 10], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 30, [39, 16, 55], ⟨247, false, (551331/1000000)⟩⟩, ⟨.polynomial 31, [75, 71, 6], ⟨247, true, (286031/1000000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨78, true, (140159/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨37, false, (656293/1000000)⟩, ⟨467, true, (100031/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [37, 21, 57], ⟨137, false, (68893/125000)⟩⟩, ⟨.polynomial 33, [64, 62, 9], ⟨137, true, (140159/500000)⟩⟩, ⟨.polynomial 34, [59, 9, 10], ⟨146, true, (287349/1000000)⟩⟩, ⟨.polynomial 35, [82, 2], ⟨123, true, (8043/62500)⟩⟩, ⟨.polynomial 36, [83, 5], ⟨234, true, (128637/1000000)⟩⟩, ⟨.polynomial 37, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 38, [73], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 83, 97, 102, 56, 54], ⟨56, false, (74059/125000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (74059/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128637/1000000)⟩, ⟨123, true, (8043/62500)⟩, ⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨137, false, (68893/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, false, (74059/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128637/1000000)⟩, ⟨123, true, (8043/62500)⟩, ⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨78, true, (140159/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨37, false, (656293/1000000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (63601/500000)⟩, ⟨279, true, (122187/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨356, true, (31733/250000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨149, false, (23253/50000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 35, 40, 43, 44, 45, 46, 47, 49, 50, 52, 53, 54, 56, 59, 60, 61, 62, 65, 66, 67, 68, 69, 71, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 102, 104, 105] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [39, 17, 64, 12, 66, 51, 46], ⟨478, true, (119993/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [40, 18, 65, 13, 64, 24], ⟨578, true, (22217/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 50, 63, 29, 68, 53, 1], ⟨468, true, (123603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 51, 64, 30, 66, 26, 1], ⟨568, true, (184317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [4, 46, 65, 68, 73, 25], ⟨357, true, (128861/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [5, 47, 66, 69, 68, 1], ⟨578, true, (34467/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [42, 2, 66, 71, 75, 32], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [43, 1, 17, 71, 43], ⟨78, false, (645627/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (645627/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (34467/250000)⟩, ⟨357, true, (128861/1000000)⟩, ⟨568, true, (184317/1000000)⟩, ⟨468, true, (123603/1000000)⟩, ⟨578, true, (22217/200000)⟩, ⟨478, true, (119993/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 24, 68, 69, 79, 67, 66], ⟨236, true, (7487/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, true⟩, [43, 14, 29, 65, 42, 37], ⟨469, false, (636331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [44, 54, 35, 17, 44], ⟨127, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [45, 55, 36, 18, 14, 63], ⟨347, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [46, 56, 37, 19, 16, 43], ⟨137, false, (483809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [47, 57, 38, 20, 68, 35], ⟨479, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [22, 28, 68, 70, 84, 25, 38], ⟨16, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [23, 29, 69, 71, 70, 33], ⟨269, true, (34419/250000)⟩⟩]
def state6 : List Endpoint := [⟨269, true, (34419/250000)⟩, ⟨16, true, (63851/500000)⟩, ⟨479, true, (4221/40000)⟩, ⟨137, false, (483809/1000000)⟩, ⟨347, true, (1921/8000)⟩, ⟨127, false, (62183/125000)⟩, ⟨469, false, (636331/1000000)⟩, ⟨236, true, (7487/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [47, 21, 65, 35, 46, 18], ⟨156, false, (309727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [48, 61, 23, 5, 20, 51], ⟨247, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 62, 24, 6, 22, 75], ⟨127, true, (235607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 63, 25, 7, 69, 66], ⟨157, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 35, 68, 69, 70, 15], ⟨356, true, (79087/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 36, 35, 65, 66, 64, 62], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 62, 8, 36, 33, 7, 84], ⟨17, true, (6369/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [13, 63, 9, 37, 78, 7], ⟨279, true, (124259/1000000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (124259/1000000)⟩, ⟨17, true, (6369/50000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (79087/500000)⟩, ⟨157, true, (22627/200000)⟩, ⟨127, true, (235607/1000000)⟩, ⟨247, false, (61191/125000)⟩, ⟨156, false, (309727/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨279, true, (124259/1000000)⟩, ⟨17, true, (6369/50000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (79087/500000)⟩, ⟨157, true, (22627/200000)⟩, ⟨127, true, (235607/1000000)⟩, ⟨247, false, (61191/125000)⟩, ⟨156, false, (309727/500000)⟩, ⟨479, true, (4221/40000)⟩, ⟨137, false, (483809/1000000)⟩, ⟨127, false, (62183/125000)⟩, ⟨236, true, (7487/62500)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (34467/250000)⟩, ⟨468, true, (123603/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨247, true, (286031/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 17, 18, 21, 25, 26, 31, 33, 38, 39, 46, 47, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [7, 20, 35, 4, 43, 3], ⟨357, true, (3327/25000)⟩⟩, ⟨.polynomial 39, [13, 54, 42], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 40, [60, 3, 39], ⟨14, true, (15669/50000)⟩⟩, ⟨.polynomial 41, [62, 55, 17], ⟨48, true, (309603/1000000)⟩⟩, ⟨.polynomial 42, [15, 51, 45], ⟨237, true, (4778/15625)⟩⟩, ⟨.polynomial 43, [40, 7, 39], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 6, [55, 6, 54, 53, 12], ⟨269, true, (155451/1000000)⟩⟩, ⟨.polynomial 7, [69, 29, 67, 58, 36], ⟨38, true, (97783/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (97783/1000000)⟩, ⟨269, true, (155451/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨237, true, (4778/15625)⟩, ⟨48, true, (309603/1000000)⟩, ⟨14, true, (15669/50000)⟩, ⟨37, true, (18161/62500)⟩, ⟨357, true, (3327/25000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [51, 49, 7, 50, 17], ⟨356, true, (31797/200000)⟩⟩, ⟨.polynomial 44, [32, 25, 55, 45, 52], ⟨459, false, (315459/1000000)⟩⟩, ⟨.polynomial 12, [71, 31, 64, 60, 42], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 15, [3, 50, 66, 55, 42], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [60, 48, 1, 50, 38], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 19, [63, 54, 50, 24, 30, 55, 23], ⟨346, true, (205609/1000000)⟩⟩, ⟨.polynomial 20, [61, 1, 48, 64, 7, 51, 32], ⟨279, true, (150077/1000000)⟩⟩, ⟨.polynomial 21, [6, 52, 50, 60, 56, 55, 33], ⟨357, true, (154711/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (154711/1000000)⟩, ⟨279, true, (150077/1000000)⟩, ⟨346, true, (205609/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨459, false, (315459/1000000)⟩, ⟨356, true, (31797/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 22, [4, 69, 71, 57, 8, 51, 49], ⟨678, true, (94387/1000000)⟩⟩, ⟨.polynomial 23, [67, 51, 4, 64, 6, 36, 44], ⟨167, true, (23793/250000)⟩⟩, ⟨.polynomial 24, [64, 0, 58, 59, 63, 53, 42], ⟨467, true, (100151/1000000)⟩⟩, ⟨.polynomial 25, [52, 75, 3], ⟨37, false, (39299/62500)⟩⟩, ⟨.polynomial 31, [69, 67, 1], ⟨247, true, (286151/1000000)⟩⟩, ⟨.polynomial 45, [46, 7, 63], ⟨146, false, (288943/500000)⟩⟩, ⟨.polynomial 33, [64, 63, 4], ⟨137, true, (70293/250000)⟩⟩, ⟨.polynomial 46, [4, 31, 57], ⟨469, true, (74669/250000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (74669/250000)⟩, ⟨137, true, (70293/250000)⟩, ⟨146, false, (288943/500000)⟩, ⟨247, true, (286151/1000000)⟩, ⟨37, false, (39299/62500)⟩, ⟨467, true, (100151/1000000)⟩, ⟨167, true, (23793/250000)⟩, ⟨678, true, (94387/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 35, [19, 33], ⟨123, true, (161173/1000000)⟩⟩, ⟨.polynomial 36, [20, 31], ⟨234, true, (159463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 17, 83, 38, 22, 70, 65], ⟨468, true, (132289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [60, 11, 83, 25, 19, 57], ⟨78, false, (77301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 69, 81, 40, 83, 16, 41], ⟨568, true, (96319/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [59, 0, 81, 86, 89, 21], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [60, 1, 82, 87, 60], ⟨56, false, (590857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 14, 83, 84, 93, 26, 82], ⟨236, true, (1/8)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (1/8)⟩, ⟨56, false, (590857/1000000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (96319/500000)⟩, ⟨78, false, (77301/125000)⟩, ⟨468, true, (132289/1000000)⟩, ⟨234, true, (159463/1000000)⟩, ⟨123, true, (161173/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [60, 69, 37, 11, 60], ⟨127, false, (7771/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 70, 38, 12, 7, 78], ⟨347, true, (243491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 71, 39, 13, 9, 59], ⟨137, false, (240121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 72, 40, 14, 83, 22], ⟨479, true, (52781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [42, 17, 83, 85, 97, 33, 37], ⟨16, true, (141399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [43, 18, 84, 86, 85, 22], ⟨269, true, (40089/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [65, 14, 0, 87, 65], ⟨469, false, (623139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [66, 15, 1, 88, 65, 29], ⟨569, false, (296523/500000)⟩⟩]
def state12 : List Endpoint := [⟨569, false, (296523/500000)⟩, ⟨469, false, (623139/1000000)⟩, ⟨269, true, (40089/250000)⟩, ⟨16, true, (141399/1000000)⟩, ⟨479, true, (52781/500000)⟩, ⟨137, false, (240121/500000)⟩, ⟨347, true, (243491/1000000)⟩, ⟨127, false, (7771/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, false, (296523/500000)⟩, ⟨469, false, (623139/1000000)⟩, ⟨16, true, (141399/1000000)⟩, ⟨479, true, (52781/500000)⟩, ⟨137, false, (240121/500000)⟩, ⟨347, true, (243491/1000000)⟩, ⟨127, false, (7771/15625)⟩, ⟨236, true, (1/8)⟩, ⟨56, false, (590857/1000000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (96319/500000)⟩, ⟨468, true, (132289/1000000)⟩, ⟨234, true, (159463/1000000)⟩, ⟨123, true, (161173/1000000)⟩, ⟨137, true, (70293/250000)⟩, ⟨146, false, (288943/500000)⟩, ⟨247, true, (286151/1000000)⟩, ⟨467, true, (100151/1000000)⟩, ⟨167, true, (23793/250000)⟩, ⟨357, true, (154711/1000000)⟩, ⟨279, true, (150077/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨459, false, (315459/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨14, true, (15669/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 27, 28, 30, 34, 37, 55, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [29, 41, 14, 5, 12, 32], ⟨247, false, (485403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [30, 42, 15, 6, 14, 55], ⟨127, true, (23973/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 20, 47, 48, 49, 21], ⟨356, true, (82177/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 21, 20, 44, 45, 43, 27], ⟨579, true, (5107/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 42, 7, 21, 29, 6, 62], ⟨17, true, (134089/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [5, 43, 1, 44, 47, 6], ⟨479, false, (413117/1000000)⟩⟩, ⟨.polynomial 39, [15, 63, 51], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 40, [69, 2, 48], ⟨14, true, (320089/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (320089/1000000)⟩, ⟨37, true, (145381/500000)⟩, ⟨479, false, (413117/1000000)⟩, ⟨17, true, (134089/1000000)⟩, ⟨579, true, (5107/40000)⟩, ⟨356, true, (82177/500000)⟩, ⟨127, true, (23973/100000)⟩, ⟨247, false, (485403/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [71, 64, 19], ⟨48, true, (318289/1000000)⟩⟩, ⟨.polynomial 42, [16, 60, 54], ⟨237, true, (311/1000)⟩⟩, ⟨.polynomial 43, [49, 6, 48], ⟨569, true, (12547/40000)⟩⟩, ⟨.polynomial 6, [64, 31, 63, 62, 10], ⟨269, true, (161719/1000000)⟩⟩, ⟨.polynomial 7, [78, 34, 76, 67, 45], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 47, [73, 23, 72, 52, 21], ⟨578, true, (27911/200000)⟩⟩, ⟨.polynomial 12, [79, 35, 72, 68, 50], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [2, 58, 74, 63, 50], ⟨358, true, (1528/15625)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨578, true, (27911/200000)⟩, ⟨38, true, (1528/15625)⟩, ⟨269, true, (161719/1000000)⟩, ⟨569, true, (12547/40000)⟩, ⟨237, true, (311/1000)⟩, ⟨48, true, (318289/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [68, 56, 1, 58, 46], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 19, [71, 62, 58, 24, 33, 63, 23], ⟨346, true, (41331/200000)⟩⟩, ⟨.polynomial 20, [69, 1, 56, 72, 6, 59, 33], ⟨279, true, (153449/1000000)⟩⟩, ⟨.polynomial 21, [16, 60, 58, 68, 64, 63, 34], ⟨357, true, (39503/250000)⟩⟩, ⟨.polynomial 22, [4, 77, 79, 65, 7, 59, 57], ⟨678, true, (23597/250000)⟩⟩, ⟨.polynomial 23, [75, 59, 4, 72, 6, 38, 52], ⟨167, true, (47593/500000)⟩⟩, ⟨.polynomial 24, [72, 0, 66, 67, 71, 61, 50], ⟨467, true, (100153/1000000)⟩⟩, ⟨.polynomial 25, [60, 83, 3], ⟨37, false, (625483/1000000)⟩⟩]
def state15 : List Endpoint := [⟨37, false, (625483/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨357, true, (39503/250000)⟩, ⟨279, true, (153449/1000000)⟩, ⟨346, true, (41331/200000)⟩, ⟨149, true, (1528/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [77, 75, 1], ⟨247, true, (286153/1000000)⟩⟩, ⟨.polynomial 45, [54, 7, 71], ⟨146, false, (14421/25000)⟩⟩, ⟨.polynomial 33, [72, 71, 4], ⟨137, true, (140593/500000)⟩⟩, ⟨.polynomial 46, [4, 30, 65], ⟨469, true, (59743/200000)⟩⟩, ⟨.polynomial 35, [18, 32], ⟨123, true, (82501/500000)⟩⟩, ⟨.polynomial 36, [19, 28], ⟨234, true, (163433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 27, 91, 39, 21, 78, 73], ⟨468, true, (33811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [68, 11, 91, 24, 18, 65], ⟨78, false, (307553/500000)⟩⟩]
def state16 : List Endpoint := [⟨78, false, (307553/500000)⟩, ⟨468, true, (33811/250000)⟩, ⟨234, true, (163433/1000000)⟩, ⟨123, true, (82501/500000)⟩, ⟨469, true, (59743/200000)⟩, ⟨137, true, (140593/500000)⟩, ⟨146, false, (14421/25000)⟩, ⟨247, true, (286153/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, false, (307553/500000)⟩, ⟨468, true, (33811/250000)⟩, ⟨234, true, (163433/1000000)⟩, ⟨123, true, (82501/500000)⟩, ⟨469, true, (59743/200000)⟩, ⟨137, true, (140593/500000)⟩, ⟨146, false, (14421/25000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨37, false, (625483/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨357, true, (39503/250000)⟩, ⟨279, true, (153449/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨358, true, (1528/15625)⟩, ⟨578, true, (27911/200000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (12547/40000)⟩, ⟨237, true, (311/1000)⟩, ⟨14, true, (320089/1000000)⟩, ⟨479, false, (413117/1000000)⟩, ⟨17, true, (134089/1000000)⟩, ⟨127, true, (23973/100000)⟩, ⟨247, false, (485403/1000000)⟩, ⟨36, true, (52381/500000)⟩, ⟨459, false, (315459/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 26, 27, 30, 31, 41, 55, 58, 59, 61, 62, 63, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 42, 53, 25, 55, 15, 16], ⟨568, true, (96717/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [34, 0, 53, 58, 61, 18], ⟨36, true, (20953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 13, 54, 55, 64, 21, 53], ⟨236, true, (3149/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [35, 41, 26, 10, 35], ⟨127, false, (248671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [36, 42, 27, 11, 6, 50], ⟨347, true, (121957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [37, 43, 28, 12, 8, 34], ⟨137, false, (239917/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [38, 44, 29, 13, 54, 20], ⟨479, true, (105563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 16, 54, 56, 68, 27, 29], ⟨16, true, (144381/1000000)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (144381/1000000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨137, false, (239917/500000)⟩, ⟨347, true, (121957/500000)⟩, ⟨127, false, (248671/500000)⟩, ⟨236, true, (3149/25000)⟩, ⟨36, true, (20953/200000)⟩, ⟨568, true, (96717/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [32, 17, 55, 57, 56, 21], ⟨269, true, (32473/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [33, 18, 56, 58, 40, 30], ⟨469, false, (77473/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [41, 14, 1, 59, 40, 36], ⟨569, false, (148011/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 49, 16, 6, 13, 43], ⟨247, false, (60621/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [41, 50, 17, 7, 15, 62], ⟨127, true, (240147/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 23, 55, 56, 57, 25], ⟨356, true, (82567/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [20, 24, 23, 52, 53, 51, 32], ⟨579, true, (128577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 50, 8, 24, 35, 7, 69], ⟨17, true, (67913/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (67913/500000)⟩, ⟨579, true, (128577/1000000)⟩, ⟨356, true, (82567/500000)⟩, ⟨127, true, (240147/1000000)⟩, ⟨247, false, (60621/125000)⟩, ⟨569, false, (148011/250000)⟩, ⟨469, false, (77473/125000)⟩, ⟨269, true, (32473/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [5, 51, 1, 52, 55, 6], ⟨479, false, (410461/1000000)⟩⟩, ⟨.polynomial 39, [15, 70, 59], ⟨37, true, (58153/200000)⟩⟩, ⟨.polynomial 40, [76, 2, 56], ⟨14, true, (160913/500000)⟩⟩, ⟨.polynomial 41, [78, 71, 20], ⟨48, true, (80311/250000)⟩⟩, ⟨.polynomial 42, [17, 67, 62], ⟨237, true, (7799/25000)⟩⟩, ⟨.polynomial 48, [30, 14, 56], ⟨469, true, (74679/250000)⟩⟩, ⟨.polynomial 43, [58, 7, 57], ⟨569, true, (314577/1000000)⟩⟩, ⟨.polynomial 6, [72, 36, 71, 70, 11], ⟨269, true, (162511/1000000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (162511/1000000)⟩, ⟨569, true, (314577/1000000)⟩, ⟨469, true, (74679/250000)⟩, ⟨237, true, (7799/25000)⟩, ⟨48, true, (80311/250000)⟩, ⟨14, true, (160913/500000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, false, (410461/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [74, 66, 62, 21, 31, 67, 20], ⟨346, true, (51709/250000)⟩⟩, ⟨.polynomial 20, [72, 39, 60, 75, 1, 63, 31], ⟨279, true, (30771/200000)⟩⟩, ⟨.polynomial 21, [12, 64, 62, 72, 68, 67, 32], ⟨357, true, (19803/125000)⟩⟩, ⟨.polynomial 45, [56, 2, 70], ⟨146, false, (576659/1000000)⟩⟩, ⟨.polynomial 35, [7, 22], ⟨123, true, (41409/250000)⟩⟩, ⟨.polynomial 36, [8, 17], ⟨234, true, (16407/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 16, 87, 28, 10, 75, 70], ⟨468, true, (136001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 4, 87, 13, 48, 64], ⟨78, false, (307347/500000)⟩⟩]
def state20 : List Endpoint := [⟨78, false, (307347/500000)⟩, ⟨468, true, (136001/1000000)⟩, ⟨234, true, (16407/100000)⟩, ⟨123, true, (41409/250000)⟩, ⟨146, false, (576659/1000000)⟩, ⟨357, true, (19803/125000)⟩, ⟨279, true, (30771/200000)⟩, ⟨346, true, (51709/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨78, false, (307347/500000)⟩, ⟨468, true, (136001/1000000)⟩, ⟨234, true, (16407/100000)⟩, ⟨123, true, (41409/250000)⟩, ⟨146, false, (576659/1000000)⟩, ⟨357, true, (19803/125000)⟩, ⟨279, true, (30771/200000)⟩, ⟨569, true, (314577/1000000)⟩, ⟨469, true, (74679/250000)⟩, ⟨237, true, (7799/25000)⟩, ⟨14, true, (160913/500000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, false, (410461/1000000)⟩, ⟨17, true, (67913/500000)⟩, ⟨127, true, (240147/1000000)⟩, ⟨247, false, (60621/125000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨127, false, (248671/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨137, true, (140593/500000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨459, false, (315459/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 19, 20, 25, 28, 30, 37, 39, 41, 42, 43, 46, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 23, 52, 53, 61, 9, 51], ⟨236, true, (126127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [33, 39, 15, 21, 3, 47], ⟨347, true, (243981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [34, 40, 16, 22, 5, 31], ⟨137, false, (479767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [18, 24, 50, 52, 63, 13, 16], ⟨16, true, (145093/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 25, 51, 53, 52, 10], ⟨269, true, (162589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [20, 26, 52, 54, 36, 17], ⟨469, false, (123809/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [37, 14, 1, 55, 36, 32], ⟨569, false, (147983/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [36, 45, 26, 5, 9, 39], ⟨247, false, (4849/10000)⟩⟩]
def state21 : List Endpoint := [⟨247, false, (4849/10000)⟩, ⟨569, false, (147983/250000)⟩, ⟨469, false, (123809/200000)⟩, ⟨269, true, (162589/1000000)⟩, ⟨16, true, (145093/1000000)⟩, ⟨137, false, (479767/1000000)⟩, ⟨347, true, (243981/1000000)⟩, ⟨236, true, (126127/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [37, 46, 27, 6, 11, 58], ⟨127, true, (48043/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 31, 51, 52, 53, 14], ⟨356, true, (165237/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 32, 31, 48, 49, 47, 17], ⟨579, true, (64367/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 46, 27, 32, 21, 7, 65], ⟨17, true, (6813/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [5, 47, 1, 48, 51, 6], ⟨479, false, (204957/500000)⟩⟩, ⟨.polynomial 40, [71, 1, 51], ⟨14, true, (16113/50000)⟩⟩, ⟨.polynomial 41, [73, 66, 15], ⟨48, true, (322001/1000000)⟩⟩, ⟨.polynomial 42, [14, 62, 57], ⟨237, true, (312127/1000000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (312127/1000000)⟩, ⟨48, true, (322001/1000000)⟩, ⟨14, true, (16113/50000)⟩, ⟨479, false, (204957/500000)⟩, ⟨17, true, (6813/50000)⟩, ⟨579, true, (64367/500000)⟩, ⟨356, true, (165237/1000000)⟩, ⟨127, true, (48043/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [52, 5, 51], ⟨569, true, (157367/500000)⟩⟩, ⟨.polynomial 6, [66, 23, 65, 64, 9], ⟨269, true, (162611/1000000)⟩⟩, ⟨.polynomial 19, [68, 60, 56, 17, 38, 61, 35], ⟨346, true, (206867/1000000)⟩⟩, ⟨.polynomial 20, [66, 43, 54, 69, 1, 57, 23], ⟨279, true, (481/3125)⟩⟩, ⟨.polynomial 21, [10, 58, 56, 66, 62, 61, 24], ⟨357, true, (15849/100000)⟩⟩, ⟨.polynomial 45, [50, 2, 64], ⟨146, false, (144157/250000)⟩⟩, ⟨.polynomial 35, [6, 19], ⟨123, true, (33149/200000)⟩⟩, ⟨.polynomial 36, [7, 15], ⟨234, true, (164179/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (164179/1000000)⟩, ⟨123, true, (33149/200000)⟩, ⟨146, false, (144157/250000)⟩, ⟨357, true, (15849/100000)⟩, ⟨279, true, (481/3125)⟩, ⟨346, true, (206867/1000000)⟩, ⟨269, true, (162611/1000000)⟩, ⟨569, true, (157367/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 14, 81, 42, 9, 69, 64], ⟨468, true, (136171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 4, 81, 36, 50, 58], ⟨78, false, (153657/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 49, 78, 79, 87, 10, 77], ⟨236, true, (31539/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [59, 65, 18, 47, 3, 73], ⟨347, true, (243993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [60, 66, 19, 48, 5, 57], ⟨137, false, (95951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [21, 50, 76, 78, 89, 15, 17], ⟨16, true, (145267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 51, 77, 79, 78, 10], ⟨269, true, (2541/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [23, 52, 78, 80, 62, 18], ⟨469, false, (77363/125000)⟩⟩]
def state24 : List Endpoint := [⟨469, false, (77363/125000)⟩, ⟨269, true, (2541/15625)⟩, ⟨16, true, (145267/1000000)⟩, ⟨137, false, (95951/200000)⟩, ⟨347, true, (243993/1000000)⟩, ⟨236, true, (31539/250000)⟩, ⟨78, false, (153657/250000)⟩, ⟨468, true, (136171/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨469, false, (77363/125000)⟩, ⟨269, true, (2541/15625)⟩, ⟨16, true, (145267/1000000)⟩, ⟨137, false, (95951/200000)⟩, ⟨347, true, (243993/1000000)⟩, ⟨236, true, (31539/250000)⟩, ⟨468, true, (136171/1000000)⟩, ⟨234, true, (164179/1000000)⟩, ⟨123, true, (33149/200000)⟩, ⟨146, false, (144157/250000)⟩, ⟨357, true, (15849/100000)⟩, ⟨279, true, (481/3125)⟩, ⟨569, true, (157367/500000)⟩, ⟨14, true, (16113/50000)⟩, ⟨469, true, (74679/250000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨127, false, (248671/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨137, true, (140593/500000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨459, false, (315459/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 18, 40, 43, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [31, 14, 1, 49, 30, 26], ⟨569, false, (295957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [30, 39, 20, 5, 8, 33], ⟨247, false, (60611/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [31, 40, 21, 6, 10, 52], ⟨127, true, (120113/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 25, 45, 46, 47, 13], ⟨356, true, (82627/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 26, 25, 42, 43, 41, 16], ⟨579, true, (128761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 40, 21, 26, 18, 7, 59], ⟨17, true, (34091/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [5, 41, 1, 42, 45, 6], ⟨479, false, (409811/1000000)⟩⟩, ⟨.polynomial 40, [65, 1, 45], ⟨14, true, (80591/250000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (80591/250000)⟩, ⟨479, false, (409811/1000000)⟩, ⟨17, true, (34091/250000)⟩, ⟨579, true, (128761/1000000)⟩, ⟨356, true, (82627/500000)⟩, ⟨127, true, (120113/500000)⟩, ⟨247, false, (60611/125000)⟩, ⟨569, false, (295957/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [67, 60, 14], ⟨48, true, (322171/1000000)⟩⟩, ⟨.polynomial 42, [14, 56, 51], ⟨237, true, (78039/250000)⟩⟩, ⟨.polynomial 43, [46, 5, 45], ⟨569, true, (314761/1000000)⟩⟩, ⟨.polynomial 6, [60, 22, 59, 58, 9], ⟨269, true, (40657/250000)⟩⟩, ⟨.polynomial 19, [62, 54, 50, 17, 32, 55, 29], ⟨346, true, (206873/1000000)⟩⟩, ⟨.polynomial 20, [60, 37, 48, 63, 1, 51, 22], ⟨279, true, (153931/1000000)⟩⟩, ⟨.polynomial 21, [10, 52, 50, 60, 56, 55, 23], ⟨357, true, (158501/1000000)⟩⟩, ⟨.polynomial 45, [44, 2, 58], ⟨146, false, (288311/500000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (288311/500000)⟩, ⟨357, true, (158501/1000000)⟩, ⟨279, true, (153931/1000000)⟩, ⟨346, true, (206873/1000000)⟩, ⟨269, true, (40657/250000)⟩, ⟨569, true, (314761/1000000)⟩, ⟨237, true, (78039/250000)⟩, ⟨48, true, (322171/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [6, 19], ⟨123, true, (41441/250000)⟩⟩, ⟨.polynomial 36, [7, 15], ⟨234, true, (82099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 14, 75, 36, 9, 63, 58], ⟨468, true, (136207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [53, 4, 75, 34, 44, 52], ⟨78, false, (614617/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 43, 72, 73, 81, 10, 71], ⟨236, true, (126161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 59, 18, 41, 3, 67], ⟨347, true, (48799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [54, 60, 19, 42, 5, 51], ⟨137, false, (479753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [21, 44, 70, 72, 83, 15, 17], ⟨16, true, (36327/250000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (36327/250000)⟩, ⟨137, false, (479753/1000000)⟩, ⟨347, true, (48799/200000)⟩, ⟨236, true, (126161/1000000)⟩, ⟨78, false, (614617/1000000)⟩, ⟨468, true, (136207/1000000)⟩, ⟨234, true, (82099/500000)⟩, ⟨123, true, (41441/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 45, 71, 73, 72, 10], ⟨269, true, (16263/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [23, 46, 72, 74, 56, 18], ⟨469, false, (618877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [57, 40, 1, 75, 56, 52], ⟨569, false, (591911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [56, 65, 46, 5, 9, 59], ⟨247, false, (242443/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 50, 70, 71, 72, 13], ⟨356, true, (165257/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 51, 50, 67, 68, 66, 18], ⟨579, true, (64383/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 65, 46, 51, 22, 6, 84], ⟨17, true, (136389/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [4, 66, 1, 67, 70, 5], ⟨479, false, (6403/15625)⟩⟩]
def state28 : List Endpoint := [⟨479, false, (6403/15625)⟩, ⟨17, true, (136389/1000000)⟩, ⟨579, true, (64383/500000)⟩, ⟨356, true, (165257/1000000)⟩, ⟨247, false, (242443/500000)⟩, ⟨569, false, (591911/1000000)⟩, ⟨469, false, (618877/1000000)⟩, ⟨269, true, (16263/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨479, false, (6403/15625)⟩, ⟨17, true, (136389/1000000)⟩, ⟨579, true, (64383/500000)⟩, ⟨356, true, (165257/1000000)⟩, ⟨247, false, (242443/500000)⟩, ⟨569, false, (591911/1000000)⟩, ⟨236, true, (126161/1000000)⟩, ⟨468, true, (136207/1000000)⟩, ⟨146, false, (288311/500000)⟩, ⟨279, true, (153931/1000000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨127, false, (248671/500000)⟩, ⟨36, true, (20953/200000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 11, 13, 16, 18, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [48, 1, 29], ⟨14, true, (322389/1000000)⟩⟩, ⟨.polynomial 41, [50, 43, 8], ⟨48, true, (322207/1000000)⟩⟩, ⟨.polynomial 42, [8, 39, 35], ⟨237, true, (312161/1000000)⟩⟩, ⟨.polynomial 43, [30, 5, 29], ⟨569, true, (157383/500000)⟩⟩, ⟨.polynomial 6, [43, 13, 42, 41, 8], ⟨269, true, (162631/1000000)⟩⟩, ⟨.polynomial 19, [45, 38, 34, 11, 19, 39, 17], ⟨346, true, (103437/500000)⟩⟩, ⟨.polynomial 20, [43, 24, 32, 46, 1, 35, 14], ⟨279, true, (153933/1000000)⟩⟩, ⟨.polynomial 21, [10, 36, 34, 43, 40, 39, 15], ⟨357, true, (19813/125000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (19813/125000)⟩, ⟨279, true, (153933/1000000)⟩, ⟨346, true, (103437/500000)⟩, ⟨269, true, (162631/1000000)⟩, ⟨569, true, (157383/500000)⟩, ⟨237, true, (312161/1000000)⟩, ⟨48, true, (322207/1000000)⟩, ⟨14, true, (322389/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [30, 2, 42], ⟨146, false, (576621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 12, 56, 22, 7, 44, 40], ⟨468, true, (27243/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [35, 2, 56, 20, 29, 34], ⟨78, false, (307307/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 28, 53, 54, 62, 8, 52], ⟨236, true, (63081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 27, 49, 51, 62, 11, 13], ⟨16, true, (72659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [17, 28, 50, 52, 36, 13], ⟨469, false, (618873/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 30, 29, 43, 44, 42, 10], ⟨579, true, (128767/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 41, 26, 30, 14, 2, 59], ⟨17, true, (27279/200000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (27279/200000)⟩, ⟨579, true, (128767/1000000)⟩, ⟨469, false, (618873/1000000)⟩, ⟨16, true, (72659/500000)⟩, ⟨236, true, (63081/500000)⟩, ⟨78, false, (307307/500000)⟩, ⟨468, true, (27243/200000)⟩, ⟨146, false, (576621/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨17, true, (27279/200000)⟩, ⟨579, true, (128767/1000000)⟩, ⟨469, false, (618873/1000000)⟩, ⟨236, true, (63081/500000)⟩, ⟨468, true, (27243/200000)⟩, ⟨357, true, (19813/125000)⟩, ⟨279, true, (153933/1000000)⟩, ⟨346, true, (103437/500000)⟩, ⟨269, true, (162631/1000000)⟩, ⟨356, true, (165257/1000000)⟩, ⟨247, false, (242443/500000)⟩, ⟨569, false, (591911/1000000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨36, true, (20953/200000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 4, 6, 8, 9, 10, 11, 19, 20, 21, 27, 29, 31, 36, 37, 39, 41, 42, 43, 45, 46, 47, 49, 51, 53, 54, 55, 58, 60, 61, 63, 64, 65, 66] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [11, 19, 1, 20, 22, 2], ⟨479, false, (409789/1000000)⟩⟩, ⟨.polynomial 40, [34, 1, 22], ⟨14, true, (64479/200000)⟩⟩, ⟨.polynomial 41, [36, 31, 6], ⟨48, true, (64443/200000)⟩⟩, ⟨.polynomial 42, [6, 29, 27], ⟨237, true, (156081/500000)⟩⟩, ⟨.polynomial 43, [24, 5, 23], ⟨569, true, (314767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 14, 37, 18, 2, 30, 28], ⟨468, true, (17027/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 20, 32, 34, 41, 4, 6], ⟨16, true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [17, 21, 33, 35, 24, 6], ⟨469, false, (77359/125000)⟩⟩]
def state31 : List Endpoint := [⟨469, false, (77359/125000)⟩, ⟨16, true, (3633/25000)⟩, ⟨468, true, (17027/125000)⟩, ⟨569, true, (314767/1000000)⟩, ⟨237, true, (156081/500000)⟩, ⟨48, true, (64443/200000)⟩, ⟨14, true, (64479/200000)⟩, ⟨479, false, (409789/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 27, 20, 22, 6, 1, 38], ⟨17, true, (34099/250000)⟩⟩, ⟨.polynomial 40, [42, 0, 30], ⟨14, true, (80599/250000)⟩⟩, ⟨.polynomial 41, [44, 39, 4], ⟨48, true, (40277/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [29, 20, 43, 24, 0, 36, 34], ⟨468, true, (136217/1000000)⟩⟩, ⟨.polynomial 41, [46, 41, 0], ⟨48, true, (322217/1000000)⟩⟩]
def state32 : List Endpoint := [⟨48, true, (322217/1000000)⟩, ⟨468, true, (136217/1000000)⟩, ⟨48, true, (40277/125000)⟩, ⟨14, true, (80599/250000)⟩, ⟨17, true, (34099/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-322217/1000000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-80599/250000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-63081/500000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-314767/1000000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-103437/500000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-156081/500000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-165257/1000000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-19813/125000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-162631/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-153933/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (322217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((322217/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (80599/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((80599/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (63081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((63081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (314767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((314767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (103437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((103437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (156081/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((156081/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (165257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((165257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (19813/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((19813/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (162631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((162631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (153933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((153933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(554099/1000000)), ((31/251),(59759/125000)), ((267969/500000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(232031/500000)), ((31/251),(232031/500000)), ((91781/125000),1)]

def box0 : Box := [((31/251),(554099/1000000)), ((31/251),(260199/500000)), ((267153/500000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((8067/31250),(91949/125000)), ((31/251),(4697/8000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((706031/1000000),1), ((31/251),(92931/200000)), ((31/251),(92931/200000)), ((144339/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(277139/500000)⟩, ⟨1,11,false,(92931/200000)⟩, ⟨2,0,false,(554099/1000000)⟩, ⟨3,12,false,(92931/200000)⟩, ⟨3,13,true,(144339/200000)⟩, ⟨4,10,true,(706031/1000000)⟩, ⟨5,4,true,(107069/200000)⟩, ⟨6,3,true,(535603/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(554099/1000000)), ((31/251),(59759/125000)), ((267153/500000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((26413/100000),(355619/500000)), ((41887/250000),(581977/1000000)), ((113017/500000),(724719/1000000)), ((103641/250000),(156699/200000)), ((706031/1000000),1), ((31/251),(92931/200000)), ((31/251),(92931/200000)), ((144339/200000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(41887/250000)⟩, ⟨8,7,false,(581977/1000000)⟩, ⟨9,6,false,(180619/250000)⟩, ⟨10,1,false,(59759/125000)⟩, ⟨10,9,true,(103641/250000)⟩, ⟨11,6,true,(26413/100000)⟩, ⟨12,8,false,(724719/1000000)⟩, ⟨13,6,false,(355619/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(554099/1000000)), ((31/251),(59759/125000)), ((107069/200000),(220/251)), ((535603/1000000),(220/251)), ((107069/200000),(220/251)), ((535603/1000000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(717991/1000000)), ((115879/250000),(156699/200000)), ((706031/1000000),1), ((31/251),(92931/200000)), ((31/251),(92931/200000)), ((144339/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(717991/1000000)⟩, ⟨15,6,true,(35767/125000)⟩, ⟨16,8,true,(138719/500000)⟩, ⟨17,7,true,(43301/200000)⟩, ⟨18,5,true,(535603/1000000)⟩, ⟨19,2,true,(107069/200000)⟩, ⟨20,7,false,(134121/250000)⟩, ⟨20,9,true,(115879/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(554099/1000000)), ((31/251),(59759/125000)), ((107069/200000),(220/251)), ((8373/15625),(220/251)), ((535767/1000000),(220/251)), ((535603/1000000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(464233/1000000)), ((31/251),(464233/1000000)), ((91781/125000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(535603/1000000)⟩, ⟨1,10,true,(141999/200000)⟩, ⟨1,11,false,(464233/1000000)⟩, ⟨3,12,false,(464233/1000000)⟩, ⟨3,13,true,(91781/125000)⟩, ⟨5,4,true,(535767/1000000)⟩, ⟨6,3,true,(8373/15625)⟩, ⟨12,8,false,(71213/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(554099/1000000)), ((31/251),(59759/125000)), ((535767/1000000),(220/251)), ((26799/50000),(220/251)), ((267969/500000),(220/251)), ((26799/50000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(232031/500000)), ((31/251),(232031/500000)), ((91781/125000),1)]
def cutGroup4 : List Cut := [⟨18,5,true,(8373/15625)⟩, ⟨19,2,true,(535767/1000000)⟩, ⟨21,4,true,(8373/15625)⟩, ⟨1,11,false,(232031/500000)⟩, ⟨3,12,false,(232031/500000)⟩, ⟨5,4,true,(267969/500000)⟩, ⟨6,3,true,(26799/50000)⟩, ⟨18,5,true,(26799/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨19,2,true,(267969/500000)⟩, ⟨21,4,true,(26799/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9328748854431/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((105998103057/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((32801657397/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((406154260791/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-358769353411/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((8226495991/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1782429789777/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((915570853913/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  exact ht14

def seeds : List Endpoint := [⟨569, false, (29616111/50200000)⟩, ⟨149, false, (23201/50000)⟩, ⟨146, false, (33131449/50200000)⟩, ⟨139, false, (4112877891019/6275000000000)⟩, ⟨138, false, (41129865874789/62750000000000)⟩, ⟨137, false, (751284233937/1255000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (3791506849269/6275000000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (76936627797469/125500000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4112877891019/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4112877891019/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (41129865874789/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((41129865874789/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (751284233937/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((751284233937/1255000000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (3791506849269/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((3791506849269/6275000000000))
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
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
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
    cap_seed hs (0,5,6) false (76936627797469/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((76936627797469/125500000000000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411273663349/627500000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 33, 28], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [62, 52, 60, 57, 15], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [66, 48, 65, 52, 23], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [48, 44, 46, 45, 13], ⟨269, true, (30283/250000)⟩⟩, ⟨.polynomial 4, [68, 39, 65, 51, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [2, 43, 52, 44, 9], ⟨234, true, (113519/1000000)⟩⟩, ⟨.polynomial 6, [43, 38, 42, 40, 11], ⟨356, true, (122263/1000000)⟩⟩, ⟨.polynomial 7, [1, 35, 51, 46, 18], ⟨347, true, (116477/500000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (116477/500000)⟩, ⟨356, true, (122263/1000000)⟩, ⟨234, true, (113519/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (30283/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 32, 63, 1, 23], ⟨357, true, (123829/1000000)⟩⟩, ⟨.polynomial 9, [65, 44, 63, 2, 28], ⟨568, true, (126409/1000000)⟩⟩, ⟨.polynomial 10, [65, 0, 64, 34, 25], ⟨578, true, (62229/500000)⟩⟩, ⟨.polynomial 11, [74, 38, 64, 57, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [9, 40, 58, 45, 19], ⟨127, true, (58041/250000)⟩⟩, ⟨.polynomial 13, [73, 41, 70, 46, 12], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [9, 44, 68, 52, 30], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [58, 40, 3, 44, 23], ⟨149, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (62229/500000)⟩, ⟨568, true, (126409/1000000)⟩, ⟨357, true, (123829/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 11, 48, 70, 7, 67, 29], ⟨356, true, (64469/500000)⟩⟩, ⟨.polynomial 17, [56, 59, 45, 66, 50, 62, 16], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 18, [60, 2, 40, 64, 14, 46, 20], ⟨279, true, (128631/1000000)⟩⟩, ⟨.polynomial 19, [2, 47, 43, 58, 51, 50, 21], ⟨357, true, (33341/250000)⟩⟩, ⟨.polynomial 20, [5, 72, 74, 52, 15, 44, 39], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 21, [67, 43, 5, 63, 9, 47, 30], ⟨167, true, (47159/500000)⟩⟩, ⟨.polynomial 22, [62, 0, 53, 54, 61, 46, 28], ⟨467, true, (100031/1000000)⟩⟩, ⟨.polynomial 23, [42, 78, 3], ⟨37, false, (650131/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, false, (650131/1000000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (33341/250000)⟩, ⟨279, true, (128631/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨356, true, (64469/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 76, 56], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 25, [82, 11, 53], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 26, [37, 71, 8], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 27, [38, 14, 55], ⟨247, false, (551331/1000000)⟩⟩, ⟨.polynomial 28, [73, 70, 5], ⟨247, true, (286031/1000000)⟩⟩, ⟨.polynomial 29, [36, 21, 57], ⟨137, false, (550541/1000000)⟩⟩, ⟨.polynomial 30, [64, 62, 8], ⟨137, true, (140159/500000)⟩⟩, ⟨.polynomial 31, [59, 8, 9], ⟨146, true, (287349/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨137, false, (550541/1000000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [80, 2], ⟨123, true, (32213/250000)⟩⟩, ⟨.polynomial 33, [56, 48], ⟨59, true, (111807/1000000)⟩⟩, ⟨.polynomial 34, [82, 6], ⟨234, true, (128637/1000000)⟩⟩, ⟨.polynomial 35, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 36, [73], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 82, 95, 99, 57, 55], ⟨56, false, (592339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 18, 93, 13, 33, 52], ⟨78, false, (639817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 71, 91, 37, 93, 24, 28], ⟨568, true, (187261/1000000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (187261/1000000)⟩, ⟨78, false, (639817/1000000)⟩, ⟨56, false, (592339/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128637/1000000)⟩, ⟨59, true, (111807/1000000)⟩, ⟨123, true, (32213/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (187261/1000000)⟩, ⟨78, false, (639817/1000000)⟩, ⟨56, false, (592339/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128637/1000000)⟩, ⟨59, true, (111807/1000000)⟩, ⟨123, true, (32213/250000)⟩, ⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (551331/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (33341/250000)⟩, ⟨279, true, (128631/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (58041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨149, false, (23201/50000)⟩, ⟨139, false, (4112877891019/6275000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 35, 40, 41, 43, 46, 47, 48, 49, 51, 52, 54, 56, 57, 59, 62, 63, 64, 65, 68, 69, 70, 71, 72, 74, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 101, 103, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [2, 40, 59, 62, 61, 0], ⟨578, true, (69181/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [35, 1, 59, 64, 66, 25], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 18, 60, 61, 69, 59, 58], ⟨236, true, (24007/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, true⟩, [35, 11, 22, 57, 34, 29], ⟨469, false, (31811/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [36, 46, 27, 14, 36], ⟨127, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [37, 47, 28, 15, 10, 55], ⟨347, true, (1921/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [38, 48, 29, 16, 13, 35], ⟨137, false, (30237/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 49, 30, 17, 60, 27], ⟨479, true, (4221/40000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (4221/40000)⟩, ⟨137, false, (30237/62500)⟩, ⟨347, true, (1921/8000)⟩, ⟨127, false, (62183/125000)⟩, ⟨469, false, (31811/50000)⟩, ⟨236, true, (24007/200000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (69181/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [19, 22, 60, 62, 74, 21, 30], ⟨16, true, (63851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [38, 51, 18, 3, 14, 41], ⟨247, false, (61191/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [39, 52, 19, 4, 17, 65], ⟨127, true, (377/1600)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 26, 57, 58, 59, 28], ⟨356, true, (31809/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 27, 26, 54, 55, 53, 51], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 51, 5, 27, 26, 4, 73], ⟨17, true, (63693/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,5, false⟩, [39, 52, 1, 54, 16, 20], ⟨57, false, (77593/200000)⟩⟩, ⟨.polynomial 37, [13, 74, 61], ⟨37, true, (18161/62500)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (18161/62500)⟩, ⟨57, false, (77593/200000)⟩, ⟨17, true, (63693/500000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (31809/200000)⟩, ⟨127, true, (377/1600)⟩, ⟨247, false, (61191/125000)⟩, ⟨16, true, (63851/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [80, 2, 58], ⟨14, true, (156693/500000)⟩⟩, ⟨.polynomial 39, [14, 69, 63], ⟨237, true, (61207/200000)⟩⟩, ⟨.polynomial 40, [58, 5, 56], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 3, [73, 37, 72, 71, 9], ⟨269, true, (78141/500000)⟩⟩, ⟨.polynomial 4, [87, 41, 85, 76, 53], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 41, [87, 71, 4, 28, 53], ⟨13, true, (59853/500000)⟩⟩, ⟨.polynomial 11, [88, 42, 82, 77, 58], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 42, [1, 64, 83, 71, 50], ⟨15, true, (1804/15625)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (1804/15625)⟩, ⟨129, true, (97783/1000000)⟩, ⟨13, true, (59853/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨269, true, (78141/500000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨237, true, (61207/200000)⟩, ⟨14, true, (156693/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [3, 68, 85, 73, 59], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 15, [78, 66, 2, 68, 55], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 43, [81, 72, 68, 23, 36, 73, 21], ⟨346, true, (41131/200000)⟩⟩, ⟨.polynomial 18, [79, 1, 65, 82, 7, 69, 39], ⟨279, true, (150209/1000000)⟩⟩, ⟨.polynomial 19, [16, 70, 68, 78, 74, 73, 40], ⟨357, true, (154721/1000000)⟩⟩, ⟨.polynomial 20, [4, 88, 90, 75, 8, 69, 66], ⟨678, true, (94387/1000000)⟩⟩, ⟨.polynomial 21, [85, 68, 4, 82, 7, 44, 61], ⟨167, true, (23793/250000)⟩⟩, ⟨.polynomial 22, [82, 0, 76, 77, 81, 71, 59], ⟨467, true, (100151/1000000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (100151/1000000)⟩, ⟨167, true, (23793/250000)⟩, ⟨678, true, (94387/1000000)⟩, ⟨357, true, (154721/1000000)⟩, ⟨279, true, (150209/1000000)⟩, ⟨346, true, (41131/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨467, true, (100151/1000000)⟩, ⟨167, true, (23793/250000)⟩, ⟨678, true, (94387/1000000)⟩, ⟨357, true, (154721/1000000)⟩, ⟨279, true, (150209/1000000)⟩, ⟨346, true, (41131/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨15, true, (1804/15625)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨237, true, (61207/200000)⟩, ⟨14, true, (156693/500000)⟩, ⟨37, true, (18161/62500)⟩, ⟨57, false, (77593/200000)⟩, ⟨17, true, (63693/500000)⟩, ⟨127, true, (377/1600)⟩, ⟨247, false, (61191/125000)⟩, ⟨479, true, (4221/40000)⟩, ⟨137, false, (30237/62500)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (69181/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 30, 31, 35, 36, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [34, 57, 3], ⟨37, false, (314387/500000)⟩⟩, ⟨.polynomial 28, [51, 49, 1], ⟨247, true, (286151/1000000)⟩⟩, ⟨.polynomial 44, [28, 7, 45], ⟨146, false, (7223/12500)⟩⟩, ⟨.polynomial 30, [46, 45, 4], ⟨137, true, (70293/250000)⟩⟩, ⟨.polynomial 45, [4, 22, 39], ⟨469, true, (74669/250000)⟩⟩, ⟨.polynomial 32, [16, 24], ⟨123, true, (80653/500000)⟩⟩, ⟨.polynomial 34, [17, 23], ⟨234, true, (15959/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [41, 10, 64, 20, 16, 38], ⟨78, false, (309199/500000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (309199/500000)⟩, ⟨234, true, (15959/100000)⟩, ⟨123, true, (80653/500000)⟩, ⟨469, true, (74669/250000)⟩, ⟨137, true, (70293/250000)⟩, ⟨146, false, (7223/12500)⟩, ⟨247, true, (286151/1000000)⟩, ⟨37, false, (314387/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 50, 62, 28, 64, 15, 29], ⟨568, true, (96361/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [40, 0, 62, 67, 69, 18], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 12, 63, 64, 72, 21, 62], ⟨236, true, (62519/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [40, 49, 27, 9, 40], ⟨127, false, (7771/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [41, 50, 28, 10, 5, 58], ⟨347, true, (15219/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [42, 51, 29, 11, 7, 39], ⟨137, false, (120057/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [43, 52, 30, 12, 63, 20], ⟨479, true, (52781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 15, 63, 65, 76, 27, 30], ⟨16, true, (141401/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (141401/1000000)⟩, ⟨479, true, (52781/500000)⟩, ⟨137, false, (120057/250000)⟩, ⟨347, true, (15219/62500)⟩, ⟨127, false, (7771/15625)⟩, ⟨236, true, (62519/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (96361/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [33, 16, 64, 66, 65, 20], ⟨269, true, (160381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [45, 12, 0, 67, 45], ⟨469, false, (311557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [44, 56, 14, 5, 11, 47], ⟨247, false, (485389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 57, 15, 6, 13, 70], ⟨127, true, (3746/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [6, 21, 62, 63, 54, 28, 34], ⟨56, false, (147447/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 22, 63, 64, 65, 24], ⟨356, true, (164361/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 23, 22, 60, 61, 59, 32], ⟨579, true, (63839/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 58, 8, 23, 35, 7, 78], ⟨17, true, (33523/250000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (33523/250000)⟩, ⟨579, true, (63839/500000)⟩, ⟨356, true, (164361/1000000)⟩, ⟨56, false, (147447/250000)⟩, ⟨127, true, (3746/15625)⟩, ⟨247, false, (485389/1000000)⟩, ⟨469, false, (311557/500000)⟩, ⟨269, true, (160381/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [48, 59, 1, 60, 63, 6], ⟨479, false, (206001/500000)⟩⟩, ⟨.polynomial 37, [15, 79, 67], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 38, [85, 2, 64], ⟨14, true, (80023/250000)⟩⟩, ⟨.polynomial 39, [16, 75, 69], ⟨237, true, (155519/500000)⟩⟩, ⟨.polynomial 40, [64, 5, 63], ⟨569, true, (156839/500000)⟩⟩, ⟨.polynomial 4, [91, 36, 89, 81, 59], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 10, [87, 21, 86, 66, 9], ⟨578, true, (139821/1000000)⟩⟩, ⟨.polynomial 11, [92, 37, 86, 82, 64], ⟨129, true, (1528/15625)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (1528/15625)⟩, ⟨578, true, (139821/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (156839/500000)⟩, ⟨237, true, (155519/500000)⟩, ⟨14, true, (80023/250000)⟩, ⟨37, true, (145381/500000)⟩, ⟨479, false, (206001/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨129, true, (1528/15625)⟩, ⟨578, true, (139821/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (156839/500000)⟩, ⟨237, true, (155519/500000)⟩, ⟨14, true, (80023/250000)⟩, ⟨37, true, (145381/500000)⟩, ⟨479, false, (206001/500000)⟩, ⟨17, true, (33523/250000)⟩, ⟨356, true, (164361/1000000)⟩, ⟨127, true, (3746/15625)⟩, ⟨247, false, (485389/1000000)⟩, ⟨137, false, (120057/250000)⟩, ⟨127, false, (7771/15625)⟩, ⟨236, true, (62519/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨146, false, (7223/12500)⟩, ⟨247, true, (286151/1000000)⟩, ⟨467, true, (100151/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 18, 20, 21, 22, 29, 30, 32, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [2, 35, 51, 40, 28], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [45, 33, 1, 35, 25], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 43, [48, 39, 35, 16, 19, 40, 15], ⟨346, true, (103331/500000)⟩⟩, ⟨.polynomial 19, [12, 36, 34, 44, 40, 39, 19], ⟨357, true, (6321/40000)⟩⟩, ⟨.polynomial 20, [3, 53, 55, 41, 6, 35, 33], ⟨678, true, (23597/250000)⟩⟩, ⟨.polynomial 21, [51, 35, 3, 48, 5, 23, 30], ⟨167, true, (47593/500000)⟩⟩, ⟨.polynomial 22, [48, 0, 42, 43, 47, 37, 28], ⟨467, true, (100153/1000000)⟩⟩, ⟨.polynomial 23, [36, 59, 3], ⟨37, false, (62547/100000)⟩⟩]
def state13 : List Endpoint := [⟨37, false, (62547/100000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨357, true, (6321/40000)⟩, ⟨346, true, (103331/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨358, true, (1528/15625)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 28, [53, 51, 1], ⟨247, true, (286153/1000000)⟩⟩, ⟨.polynomial 44, [32, 6, 47], ⟨146, false, (576833/1000000)⟩⟩, ⟨.polynomial 30, [48, 47, 4], ⟨137, true, (140593/500000)⟩⟩, ⟨.polynomial 32, [15, 23], ⟨123, true, (165027/1000000)⟩⟩, ⟨.polynomial 34, [16, 23], ⟨234, true, (163457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [42, 9, 65, 19, 15, 40], ⟨78, false, (615093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [6, 51, 63, 29, 65, 13, 15], ⟨568, true, (4837/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [42, 0, 63, 68, 70, 17], ⟨36, true, (20953/200000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (20953/200000)⟩, ⟨568, true, (4837/25000)⟩, ⟨78, false, (615093/1000000)⟩, ⟨234, true, (163457/1000000)⟩, ⟨123, true, (165027/1000000)⟩, ⟨137, true, (140593/500000)⟩, ⟨146, false, (576833/1000000)⟩, ⟨247, true, (286153/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 11, 64, 65, 73, 20, 63], ⟨236, true, (62983/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [43, 50, 27, 8, 43], ⟨127, false, (248671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [44, 51, 28, 9, 5, 59], ⟨347, true, (60979/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [45, 52, 29, 10, 7, 42], ⟨137, false, (479831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [46, 53, 30, 11, 64, 18], ⟨479, true, (105563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 14, 64, 66, 77, 26, 29], ⟨16, true, (144383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [33, 15, 65, 67, 47, 29], ⟨469, false, (619563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [46, 56, 12, 4, 10, 49], ⟨247, false, (96993/200000)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (96993/200000)⟩, ⟨469, false, (619563/1000000)⟩, ⟨16, true, (144383/1000000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨137, false, (479831/1000000)⟩, ⟨347, true, (60979/250000)⟩, ⟨127, false, (248671/500000)⟩, ⟨236, true, (62983/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 57, 13, 5, 12, 70], ⟨127, true, (4803/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 19, 62, 63, 64, 21], ⟨356, true, (165137/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [16, 20, 19, 59, 60, 58, 29], ⟨579, true, (64289/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 57, 6, 20, 32, 5, 77], ⟨17, true, (67921/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [49, 58, 1, 59, 62, 5], ⟨479, false, (409571/1000000)⟩⟩, ⟨.polynomial 37, [13, 78, 66], ⟨37, true, (58153/200000)⟩⟩, ⟨.polynomial 38, [84, 2, 63], ⟨14, true, (160921/500000)⟩⟩, ⟨.polynomial 39, [14, 74, 68], ⟨237, true, (155983/500000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (155983/500000)⟩, ⟨14, true, (160921/500000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, false, (409571/1000000)⟩, ⟨17, true, (67921/500000)⟩, ⟨579, true, (64289/500000)⟩, ⟨356, true, (165137/1000000)⟩, ⟨127, true, (4803/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (155983/500000)⟩, ⟨14, true, (160921/500000)⟩, ⟨37, true, (58153/200000)⟩, ⟨479, false, (409571/1000000)⟩, ⟨17, true, (67921/500000)⟩, ⟨579, true, (64289/500000)⟩, ⟨356, true, (165137/1000000)⟩, ⟨127, true, (4803/20000)⟩, ⟨247, false, (96993/200000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨137, false, (479831/1000000)⟩, ⟨127, false, (248671/500000)⟩, ⟨236, true, (62983/500000)⟩, ⟨137, true, (140593/500000)⟩, ⟨146, false, (576833/1000000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨678, true, (23597/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 21, 22, 23, 25, 26, 27, 34, 51, 52, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [29, 5, 28], ⟨569, true, (157289/500000)⟩⟩, ⟨.polynomial 43, [42, 35, 32, 13, 16, 36, 12], ⟨346, true, (206837/1000000)⟩⟩, ⟨.polynomial 19, [8, 33, 31, 39, 36, 35, 16], ⟨357, true, (79213/500000)⟩⟩, ⟨.polynomial 44, [26, 1, 38], ⟨146, false, (288329/500000)⟩⟩, ⟨.polynomial 32, [4, 14], ⟨123, true, (4141/25000)⟩⟩, ⟨.polynomial 34, [5, 13], ⟨234, true, (82037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [33, 3, 53, 8, 25, 32], ⟨78, false, (153673/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 25, 50, 51, 57, 7, 49], ⟨236, true, (7883/62500)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (7883/62500)⟩, ⟨78, false, (153673/250000)⟩, ⟨234, true, (82037/500000)⟩, ⟨123, true, (4141/25000)⟩, ⟨146, false, (288329/500000)⟩, ⟨357, true, (79213/500000)⟩, ⟨346, true, (206837/1000000)⟩, ⟨569, true, (157289/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [33, 39, 15, 23, 2, 45], ⟨347, true, (121991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [34, 40, 16, 24, 4, 32], ⟨137, false, (239883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [18, 26, 48, 50, 59, 11, 14], ⟨16, true, (145099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [19, 27, 49, 51, 35, 14], ⟨469, false, (77359/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [35, 43, 25, 3, 6, 37], ⟨247, false, (4849/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [36, 44, 26, 4, 8, 54], ⟨127, true, (48043/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 31, 48, 49, 50, 11], ⟨356, true, (82619/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 32, 31, 46, 47, 45, 14], ⟨579, true, (64367/500000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (64367/500000)⟩, ⟨356, true, (82619/500000)⟩, ⟨127, true, (48043/200000)⟩, ⟨247, false, (4849/10000)⟩, ⟨469, false, (77359/125000)⟩, ⟨16, true, (145099/1000000)⟩, ⟨137, false, (239883/500000)⟩, ⟨347, true, (121991/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 44, 25, 32, 17, 5, 61], ⟨17, true, (5451/40000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [39, 45, 1, 46, 49, 5], ⟨479, false, (204549/500000)⟩⟩, ⟨.polynomial 38, [66, 1, 49], ⟨14, true, (12891/40000)⟩⟩, ⟨.polynomial 39, [11, 57, 53], ⟨237, true, (4877/15625)⟩⟩, ⟨.polynomial 40, [49, 4, 48], ⟨569, true, (157367/500000)⟩⟩, ⟨.polynomial 43, [62, 55, 52, 13, 36, 56, 32], ⟨346, true, (206867/1000000)⟩⟩, ⟨.polynomial 19, [7, 53, 51, 59, 56, 55, 18], ⟨357, true, (158491/1000000)⟩⟩, ⟨.polynomial 44, [46, 1, 58], ⟨146, false, (144157/250000)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (144157/250000)⟩, ⟨357, true, (158491/1000000)⟩, ⟨346, true, (206867/1000000)⟩, ⟨569, true, (157367/500000)⟩, ⟨237, true, (4877/15625)⟩, ⟨14, true, (12891/40000)⟩, ⟨479, false, (204549/500000)⟩, ⟨17, true, (5451/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [4, 14], ⟨123, true, (82873/500000)⟩⟩, ⟨.polynomial 34, [5, 12], ⟨234, true, (164179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [53, 3, 73, 28, 45, 52], ⟨78, false, (614627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 45, 70, 71, 77, 7, 69], ⟨236, true, (31539/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 59, 14, 43, 2, 65], ⟨347, true, (243993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 45, 67, 69, 78, 10, 12], ⟨16, true, (18159/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [17, 46, 68, 70, 54, 12], ⟨469, false, (618747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [54, 62, 44, 2, 5, 56], ⟨247, false, (60611/125000)⟩⟩]
def state20 : List Endpoint := [⟨247, false, (60611/125000)⟩, ⟨469, false, (618747/1000000)⟩, ⟨16, true, (18159/125000)⟩, ⟨347, true, (243993/1000000)⟩, ⟨236, true, (31539/250000)⟩, ⟨78, false, (614627/1000000)⟩, ⟨234, true, (164179/1000000)⟩, ⟨123, true, (82873/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨247, false, (60611/125000)⟩, ⟨469, false, (618747/1000000)⟩, ⟨16, true, (18159/125000)⟩, ⟨347, true, (243993/1000000)⟩, ⟨236, true, (31539/250000)⟩, ⟨123, true, (82873/500000)⟩, ⟨146, false, (144157/250000)⟩, ⟨569, true, (157367/500000)⟩, ⟨14, true, (12891/40000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨127, false, (248671/500000)⟩, ⟨137, true, (140593/500000)⟩, ⟨247, true, (286153/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨167, true, (47593/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 7, 8, 11, 13, 41, 43, 45, 47, 48, 49, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 77, 78, 80, 81] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [18, 24, 11, 3, 5, 32], ⟨127, true, (120113/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 15, 14, 25, 26, 24, 8], ⟨579, true, (128761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 23, 11, 15, 10, 4, 35], ⟨17, true, (68189/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [20, 24, 1, 25, 28, 4], ⟨479, false, (102253/250000)⟩⟩, ⟨.polynomial 38, [39, 1, 28], ⟨14, true, (161189/500000)⟩⟩, ⟨.polynomial 39, [9, 34, 31], ⟨237, true, (78039/250000)⟩⟩, ⟨.polynomial 40, [28, 4, 27], ⟨569, true, (314761/1000000)⟩⟩, ⟨.polynomial 43, [39, 33, 31, 11, 19, 34, 17], ⟨346, true, (206873/1000000)⟩⟩]
def state21 : List Endpoint := [⟨346, true, (206873/1000000)⟩, ⟨569, true, (314761/1000000)⟩, ⟨237, true, (78039/250000)⟩, ⟨14, true, (161189/500000)⟩, ⟨479, false, (102253/250000)⟩, ⟨17, true, (68189/500000)⟩, ⟨579, true, (128761/1000000)⟩, ⟨127, true, (120113/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [26, 0, 35], ⟨146, false, (288311/500000)⟩⟩, ⟨.polynomial 34, [3, 9], ⟨234, true, (82099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [30, 34, 9, 22, 0, 38], ⟨347, true, (48799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 24, 40, 42, 47, 6, 8], ⟨16, true, (145313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [12, 25, 41, 43, 31, 8], ⟨469, false, (154681/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [31, 37, 24, 2, 3, 33], ⟨247, false, (242443/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 28, 27, 38, 39, 37, 7], ⟨579, true, (64383/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 36, 24, 28, 10, 3, 48], ⟨17, true, (68201/500000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (68201/500000)⟩, ⟨579, true, (64383/500000)⟩, ⟨247, false, (242443/500000)⟩, ⟨469, false, (154681/250000)⟩, ⟨16, true, (145313/1000000)⟩, ⟨347, true, (48799/200000)⟩, ⟨234, true, (82099/500000)⟩, ⟨146, false, (288311/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨17, true, (68201/500000)⟩, ⟨579, true, (64383/500000)⟩, ⟨247, false, (242443/500000)⟩, ⟨469, false, (154681/250000)⟩, ⟨479, true, (105563/1000000)⟩, ⟨467, true, (100153/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨249, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 25, 29, 31, 32, 33, 35, 37, 38, 40, 41, 45, 46, 47, 49, 50, 51, 52] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,9, true⟩, [8, 10, 1, 11, 13, 3], ⟨479, false, (102249/250000)⟩⟩, ⟨.polynomial 38, [20, 1, 13], ⟨14, true, (161201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [4, 7, 16, 18, 22, 0, 2], ⟨16, true, (145323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [5, 8, 17, 19, 12, 2], ⟨469, false, (3867/6250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 14, 8, 9, 2, 1, 21], ⟨17, true, (17051/125000)⟩⟩, ⟨.polynomial 38, [24, 0, 17], ⟨14, true, (40301/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [8, 11, 20, 22, 26, 0, 1], ⟨16, true, (5813/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 17, 11, 12, 1, 0, 24], ⟨17, true, (136409/1000000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (136409/1000000)⟩, ⟨16, true, (5813/40000)⟩, ⟨14, true, (40301/125000)⟩, ⟨17, true, (17051/125000)⟩, ⟨469, false, (3867/6250)⟩, ⟨16, true, (145323/1000000)⟩, ⟨14, true, (161201/500000)⟩, ⟨479, false, (102249/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [27, 0, 20], ⟨14, true, (322409/1000000)⟩⟩]
def state24 : List Endpoint := [⟨14, true, (322409/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-322409/1000000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[2]),(-1,[4])]
def factor7 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (322409/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((322409/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(277043/500000)), ((31/251),(59759/125000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(92793/200000)), ((31/251),(231977/500000)), ((91781/125000),1)]

def box0 : Box := [((31/251),(277043/500000)), ((31/251),(59759/125000)), ((536007/1000000),(220/251)), ((67003/125000),(220/251)), ((67003/125000),(220/251)), ((67003/125000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(463993/1000000)), ((31/251),(463993/1000000)), ((91781/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(463993/1000000)⟩, ⟨1,0,false,(277043/500000)⟩, ⟨2,12,false,(463993/1000000)⟩, ⟨3,4,true,(536007/1000000)⟩, ⟨4,3,true,(67003/125000)⟩, ⟨5,5,true,(67003/125000)⟩, ⟨6,2,true,(536007/1000000)⟩, ⟨7,4,true,(67003/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(277043/500000)), ((31/251),(59759/125000)), ((107207/200000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((35767/125000),(355619/500000)), ((43301/200000),(134121/250000)), ((138719/500000),(71213/100000)), ((115879/250000),(156699/200000)), ((141999/200000),1), ((31/251),(92793/200000)), ((31/251),(231977/500000)), ((91781/125000),1)]
def cutGroup1 : List Cut := [⟨0,11,false,(92793/200000)⟩, ⟨2,12,false,(92793/200000)⟩, ⟨3,4,true,(107207/200000)⟩, ⟨4,3,true,(268021/500000)⟩, ⟨5,5,true,(268021/500000)⟩, ⟨6,2,true,(107207/200000)⟩, ⟨2,12,false,(231977/500000)⟩, ⟨3,4,true,(268023/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨6,2,true,(268023/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmp
