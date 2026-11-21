module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppm

/-! The scalar contradiction of the BC/FS route Rpmmpmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-495271948337/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6192078714839/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4909086503517/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-112397/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13070825285161/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((24777170417303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨156, false, (11653351101/15750250000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨256, false, (29812968833/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3545337031073/10040000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (12517911839/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((12517911839/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23389461/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23389461/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (29812968833/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((29812968833/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((166001407571509/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52504236289/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52504236289/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141558251/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141558251/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52147493001/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52147493001/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3449520288403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3449520288403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,6⟩
def clause : Clause := [[(-1,[25, 356]), (-1,[35, 256]), (1,[56, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,3,6,7⟩
def clause : Clause := [[(-1,[235, 567]), (1,[256, 357]), (-1,[257, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (-1,[369, 25]), (1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (1,[247, 35]), (-1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 50, 46], ⟨356, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [60, 43, 58, 45, 23], ⟨358, true, (23921/200000)⟩⟩, ⟨.polynomial 2, [62, 41, 60, 45, 22], ⟨346, true, (24879/200000)⟩⟩, ⟨.polynomial 3, [62, 42, 61, 44, 2], ⟨13, true, (149887/500000)⟩⟩, ⟨.polynomial 3, [63, 43, 62, 45, 24], ⟨356, true, (173049/1000000)⟩⟩, ⟨.polynomial 4, [65, 38, 60, 47, 11], ⟨48, true, (126173/1000000)⟩⟩, ⟨.polynomial 5, [49, 39, 48, 41, 12], ⟨148, true, (1043/8000)⟩⟩, ⟨.polynomial 6, [72, 2, 66, 53, 18], ⟨56, true, (59411/200000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (59411/200000)⟩, ⟨148, true, (1043/8000)⟩, ⟨48, true, (126173/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨13, true, (149887/500000)⟩, ⟨346, true, (24879/200000)⟩, ⟨358, true, (23921/200000)⟩, ⟨356, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [73, 48, 67, 53, 19], ⟨57, true, (26791/250000)⟩⟩, ⟨.polynomial 8, [60, 35, 54, 4, 16], ⟨357, true, (170399/1000000)⟩⟩, ⟨.polynomial 9, [57, 35, 56, 37, 10], ⟨259, true, (32553/200000)⟩⟩, ⟨.polynomial 10, [7, 38, 64, 52, 12], ⟨15, true, (28097/250000)⟩⟩, ⟨.polynomial 11, [70, 38, 4, 50, 11], ⟨67, true, (95213/1000000)⟩⟩, ⟨.polynomial 12, [9, 59, 52, 78, 71, 60, 24], ⟨16, true, (174347/1000000)⟩⟩, ⟨.polynomial 13, [72, 3, 50, 79, 70, 60, 25], ⟨69, true, (4529/31250)⟩⟩, ⟨.polynomial 14, [81, 54, 63, 11, 78, 58, 25], ⟨46, true, (2827/20000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (2827/20000)⟩, ⟨69, true, (4529/31250)⟩, ⟨16, true, (174347/1000000)⟩, ⟨67, true, (95213/1000000)⟩, ⟨15, true, (28097/250000)⟩, ⟨259, true, (32553/200000)⟩, ⟨357, true, (170399/1000000)⟩, ⟨57, true, (26791/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [75, 45, 14, 70, 73, 50, 30], ⟨347, true, (11593/100000)⟩⟩, ⟨.polynomial 16, [75, 1, 14], ⟨34, true, (71749/200000)⟩⟩, ⟨.polynomial 17, [39, 76, 13], ⟨56, false, (305223/500000)⟩⟩, ⟨.polynomial 18, [77, 5, 58], ⟨13, true, (360347/1000000)⟩⟩, ⟨.polynomial 19, [78, 7, 58], ⟨37, true, (281213/1000000)⟩⟩, ⟨.polynomial 20, [79, 6, 57], ⟨39, true, (20683/62500)⟩⟩, ⟨.polynomial 21, [47, 3], ⟨59, true, (56257/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [44, 18, 15, 81, 36, 25], ⟨569, false, (163683/250000)⟩⟩]
def state2 : List Endpoint := [⟨569, false, (163683/250000)⟩, ⟨59, true, (56257/500000)⟩, ⟨39, true, (20683/62500)⟩, ⟨37, true, (281213/1000000)⟩, ⟨13, true, (360347/1000000)⟩, ⟨56, false, (305223/500000)⟩, ⟨34, true, (71749/200000)⟩, ⟨347, true, (11593/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [45, 14, 15, 3, 18, 66, 57], ⟨478, true, (99449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,5, false⟩, [45, 64, 11, 83, 90, 36, 72], ⟨256, false, (468589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 65, 12, 84, 8, 69], ⟨346, true, (125187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [47, 66, 13, 85, 43, 32], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [48, 67, 14, 86, 43, 32], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 66, 81, 87, 83, 12, 4], ⟨467, true, (24461/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [47, 64, 21, 84, 93, 78, 76], ⟨267, true, (23831/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 4, 79, 81, 93, 10, 85], ⟨67, true, (119521/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (119521/1000000)⟩, ⟨267, true, (23831/200000)⟩, ⟨467, true, (24461/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨346, true, (125187/1000000)⟩, ⟨256, false, (468589/1000000)⟩, ⟨478, true, (99449/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (119521/1000000)⟩, ⟨267, true, (23831/200000)⟩, ⟨467, true, (24461/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨346, true, (125187/1000000)⟩, ⟨256, false, (468589/1000000)⟩, ⟨569, false, (163683/250000)⟩, ⟨59, true, (56257/500000)⟩, ⟨39, true, (20683/62500)⟩, ⟨13, true, (360347/1000000)⟩, ⟨56, false, (305223/500000)⟩, ⟨46, true, (2827/20000)⟩, ⟨15, true, (28097/250000)⟩, ⟨357, true, (170399/1000000)⟩, ⟨148, true, (1043/8000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨358, true, (23921/200000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 20, 22, 25, 27, 30, 35, 38, 40, 41, 42, 43, 44, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 93, 95, 96, 97, 98, 99] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [23, 16, 50, 54, 64, 10, 13], ⟨16, true, (194453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [24, 17, 51, 55, 63, 10, 9], ⟨69, true, (11473/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [25, 16, 51, 55, 53, 47], ⟨157, true, (28519/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 3,5, false⟩, [9, 36, 4, 52, 58, 19], ⟨357, true, (172081/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 35, 6, 41, 42, 38, 36], ⟨579, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 36, 38, 2, 53, 52, 10], ⟨347, true, (4403/25000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [13, 36, 1, 39, 71, 69, 68], ⟨27, true, (52229/500000)⟩⟩, ⟨.polynomial 22, [68, 34], ⟨58, true, (78141/200000)⟩⟩]
def state4 : List Endpoint := [⟨58, true, (78141/200000)⟩, ⟨27, true, (52229/500000)⟩, ⟨347, true, (4403/25000)⟩, ⟨579, true, (29129/250000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨157, true, (28519/200000)⟩, ⟨69, true, (11473/62500)⟩, ⟨16, true, (194453/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 23, [63, 29], ⟨258, true, (460923/1000000)⟩⟩, ⟨.polynomial 24, [69, 21, 14], ⟨34, true, (359537/1000000)⟩⟩, ⟨.polynomial 25, [70, 9, 54], ⟨13, true, (380453/1000000)⟩⟩, ⟨.polynomial 26, [71, 11, 54], ⟨37, true, (305521/1000000)⟩⟩, ⟨.polynomial 27, [72, 10, 53], ⟨39, true, (11549/31250)⟩⟩, ⟨.polynomial 28, [36, 62, 9], ⟨237, false, (121977/250000)⟩⟩, ⟨.polynomial 29, [63, 15, 47], ⟨256, true, (61031/200000)⟩⟩, ⟨.polynomial 30, [12, 48, 46], ⟨156, true, (65719/200000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (65719/200000)⟩, ⟨256, true, (61031/200000)⟩, ⟨237, false, (121977/250000)⟩, ⟨39, true, (11549/31250)⟩, ⟨37, true, (305521/1000000)⟩, ⟨13, true, (380453/1000000)⟩, ⟨34, true, (359537/1000000)⟩, ⟨258, true, (460923/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [49, 11, 46], ⟨569, true, (75629/250000)⟩⟩, ⟨.polynomial 32, [78, 74, 6, 25, 43], ⟨15, true, (128809/1000000)⟩⟩, ⟨.polynomial 2, [8, 62, 78, 65, 46], ⟨346, true, (125299/1000000)⟩⟩, ⟨.polynomial 7, [84, 15, 80, 68, 42], ⟨57, true, (125403/1000000)⟩⟩, ⟨.polynomial 33, [71, 16, 69, 65, 43], ⟨157, true, (17919/125000)⟩⟩, ⟨.polynomial 9, [72, 4, 6, 55, 24], ⟨259, true, (7243/40000)⟩⟩, ⟨.polynomial 34, [81, 61, 14, 68, 40], ⟨48, true, (5473/40000)⟩⟩, ⟨.polynomial 35, [74, 83, 7, 90, 8, 12, 52], ⟨126, true, (50813/250000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (50813/250000)⟩, ⟨48, true, (5473/40000)⟩, ⟨259, true, (7243/40000)⟩, ⟨157, true, (17919/125000)⟩, ⟨57, true, (125403/1000000)⟩, ⟨346, true, (125299/1000000)⟩, ⟨15, true, (128809/1000000)⟩, ⟨569, true, (75629/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 12, [13, 9, 68, 89, 84, 75, 47], ⟨16, true, (13591/62500)⟩⟩, ⟨.polynomial 13, [85, 3, 66, 90, 12, 10, 48], ⟨69, true, (12099/62500)⟩⟩, ⟨.polynomial 36, [92, 22, 84, 81, 19, 74, 55], ⟨247, true, (30613/250000)⟩⟩, ⟨.polynomial 14, [93, 71, 79, 16, 90, 74, 49], ⟨46, true, (76359/500000)⟩⟩, ⟨.polynomial 16, [88, 0, 9], ⟨34, true, (371017/1000000)⟩⟩, ⟨.polynomial 18, [89, 4, 73], ⟨13, true, (6304/15625)⟩⟩, ⟨.polynomial 20, [90, 4, 71], ⟨39, true, (5931/15625)⟩⟩, ⟨.polynomial 37, [89, 11, 71], ⟨45, true, (311403/1000000)⟩⟩]
def state7 : List Endpoint := [⟨45, true, (311403/1000000)⟩, ⟨39, true, (5931/15625)⟩, ⟨13, true, (6304/15625)⟩, ⟨34, true, (371017/1000000)⟩, ⟨46, true, (76359/500000)⟩, ⟨247, true, (30613/250000)⟩, ⟨69, true, (12099/62500)⟩, ⟨16, true, (13591/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [5, 81, 72], ⟨245, true, (77113/250000)⟩⟩, ⟨.polynomial 39, [21, 60], ⟨78, true, (2142/15625)⟩⟩, ⟨.polynomial 21, [17, 45], ⟨59, true, (60999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [64, 31, 15, 23, 12, 81, 74], ⟨478, true, (25401/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 80, 11, 96, 7, 83], ⟨346, true, (126917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 81, 12, 97, 14, 83, 52], ⟨468, true, (104441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 80, 94, 98, 96, 32, 2], ⟨467, true, (173/1600)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [64, 79, 19, 97, 102, 91, 24], ⟨267, true, (122833/1000000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (122833/1000000)⟩, ⟨467, true, (173/1600)⟩, ⟨468, true, (104441/1000000)⟩, ⟨346, true, (126917/1000000)⟩, ⟨478, true, (25401/250000)⟩, ⟨59, true, (60999/500000)⟩, ⟨78, true, (2142/15625)⟩, ⟨245, true, (77113/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (122833/1000000)⟩, ⟨467, true, (173/1600)⟩, ⟨468, true, (104441/1000000)⟩, ⟨346, true, (126917/1000000)⟩, ⟨59, true, (60999/500000)⟩, ⟨78, true, (2142/15625)⟩, ⟨245, true, (77113/250000)⟩, ⟨45, true, (311403/1000000)⟩, ⟨39, true, (5931/15625)⟩, ⟨13, true, (6304/15625)⟩, ⟨46, true, (76359/500000)⟩, ⟨126, true, (50813/250000)⟩, ⟨48, true, (5473/40000)⟩, ⟨157, true, (17919/125000)⟩, ⟨57, true, (125403/1000000)⟩, ⟨15, true, (128809/1000000)⟩, ⟨569, true, (75629/250000)⟩, ⟨256, true, (61031/200000)⟩, ⟨237, false, (121977/250000)⟩, ⟨37, true, (305521/1000000)⟩, ⟨258, true, (460923/1000000)⟩, ⟨27, true, (52229/500000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨67, true, (119521/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨256, false, (468589/1000000)⟩, ⟨56, false, (305223/500000)⟩, ⟨148, true, (1043/8000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨358, true, (23921/200000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 16, 17, 19, 20, 22, 23, 25, 26, 28, 31, 33, 36, 40, 43, 44, 46, 51, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [27, 44, 23, 14, 12, 50, 2], ⟨478, true, (51013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 4, 62, 63, 22, 20, 67], ⟨67, true, (2503/20000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [37, 31, 19, 64, 74, 11, 17], ⟨16, true, (223237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [38, 32, 20, 65, 73, 11, 7], ⟨69, true, (106361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [38, 59, 15, 66, 24, 34, 50], ⟨568, true, (186057/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 5,8, true⟩, [31, 49, 5, 64, 25, 0], ⟨578, true, (32101/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 49, 7, 54, 55, 51, 22], ⟨579, true, (119489/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [31, 50, 51, 20, 65, 64, 10], ⟨347, true, (35293/200000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (35293/200000)⟩, ⟨579, true, (119489/1000000)⟩, ⟨578, true, (32101/250000)⟩, ⟨568, true, (186057/1000000)⟩, ⟨69, true, (106361/500000)⟩, ⟨16, true, (223237/1000000)⟩, ⟨67, true, (2503/20000)⟩, ⟨478, true, (51013/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [76, 18, 11], ⟨34, true, (74527/200000)⟩⟩, ⟨.polynomial 25, [77, 6, 64], ⟨13, true, (409237/1000000)⟩⟩, ⟨.polynomial 26, [78, 8, 64], ⟨37, true, (6223/20000)⟩⟩, ⟨.polynomial 27, [79, 7, 63], ⟨39, true, (199361/500000)⟩⟩, ⟨.polynomial 40, [26, 17, 6], ⟨58, true, (78179/200000)⟩⟩, ⟨.polynomial 29, [72, 13, 57], ⟨256, true, (308833/1000000)⟩⟩, ⟨.polynomial 31, [58, 7, 56], ⟨569, true, (305489/1000000)⟩⟩, ⟨.polynomial 32, [84, 80, 5, 19, 53], ⟨15, true, (17169/125000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (17169/125000)⟩, ⟨569, true, (305489/1000000)⟩, ⟨256, true, (308833/1000000)⟩, ⟨58, true, (78179/200000)⟩, ⟨39, true, (199361/500000)⟩, ⟨37, true, (6223/20000)⟩, ⟨13, true, (409237/1000000)⟩, ⟨34, true, (74527/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [7, 71, 84, 73, 56], ⟨346, true, (25429/200000)⟩⟩, ⟨.polynomial 34, [84, 67, 4, 73, 48], ⟨48, true, (4277/31250)⟩⟩, ⟨.polynomial 12, [8, 4, 73, 91, 86, 78, 53], ⟨16, true, (2889/12500)⟩⟩, ⟨.polynomial 14, [93, 74, 80, 9, 90, 76, 53], ⟨46, true, (78387/500000)⟩⟩, ⟨.polynomial 16, [88, 0, 3], ⟨34, true, (376919/1000000)⟩⟩, ⟨.polynomial 18, [89, 2, 76], ⟨13, true, (2607/6250)⟩⟩, ⟨.polynomial 21, [7, 49], ⟨59, true, (123197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [63, 78, 4, 91, 64, 7], ⟨56, false, (152531/250000)⟩⟩]
def state11 : List Endpoint := [⟨56, false, (152531/250000)⟩, ⟨59, true, (123197/1000000)⟩, ⟨13, true, (2607/6250)⟩, ⟨34, true, (376919/1000000)⟩, ⟨46, true, (78387/500000)⟩, ⟨16, true, (2889/12500)⟩, ⟨48, true, (4277/31250)⟩, ⟨346, true, (25429/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 79, 5, 92, 3, 81], ⟨346, true, (31937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [65, 80, 6, 93, 7, 81, 53], ⟨468, true, (104447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [65, 79, 90, 94, 92, 18, 25], ⟨467, true, (108251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [64, 78, 41, 93, 98, 88, 13], ⟨267, true, (2467/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 72, 26, 42, 10, 78, 2], ⟨478, true, (51019/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 4, 90, 91, 50, 18, 95], ⟨67, true, (125957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [65, 59, 16, 92, 102, 8, 14], ⟨16, true, (231413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [66, 60, 17, 93, 101, 19, 8], ⟨69, true, (222119/1000000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (222119/1000000)⟩, ⟨16, true, (231413/1000000)⟩, ⟨67, true, (125957/1000000)⟩, ⟨478, true, (51019/500000)⟩, ⟨267, true, (2467/20000)⟩, ⟨467, true, (108251/1000000)⟩, ⟨468, true, (104447/1000000)⟩, ⟨346, true, (31937/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨69, true, (222119/1000000)⟩, ⟨16, true, (231413/1000000)⟩, ⟨67, true, (125957/1000000)⟩, ⟨478, true, (51019/500000)⟩, ⟨267, true, (2467/20000)⟩, ⟨467, true, (108251/1000000)⟩, ⟨346, true, (31937/250000)⟩, ⟨56, false, (152531/250000)⟩, ⟨59, true, (123197/1000000)⟩, ⟨46, true, (78387/500000)⟩, ⟨569, true, (305489/1000000)⟩, ⟨245, true, (77113/250000)⟩, ⟨45, true, (311403/1000000)⟩, ⟨157, true, (17919/125000)⟩, ⟨57, true, (125403/1000000)⟩, ⟨237, false, (121977/250000)⟩, ⟨27, true, (52229/500000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨148, true, (1043/8000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 17, 38, 39, 45, 46, 50, 53, 54, 56, 57, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 33, 5, 37, 38, 35, 10], ⟨579, true, (23973/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [19, 34, 35, 14, 48, 47, 7], ⟨347, true, (17663/100000)⟩⟩, ⟨.polynomial 24, [59, 11, 8], ⟨34, true, (188761/500000)⟩⟩, ⟨.polynomial 25, [60, 4, 47], ⟨13, true, (417413/1000000)⟩⟩, ⟨.polynomial 26, [61, 6, 47], ⟨37, true, (311957/1000000)⟩⟩, ⟨.polynomial 27, [62, 5, 46], ⟨39, true, (408119/1000000)⟩⟩, ⟨.polynomial 29, [54, 10, 40], ⟨256, true, (6187/20000)⟩⟩, ⟨.polynomial 31, [41, 6, 39], ⟨569, true, (61173/200000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (61173/200000)⟩, ⟨256, true, (6187/20000)⟩, ⟨39, true, (408119/1000000)⟩, ⟨37, true, (311957/1000000)⟩, ⟨13, true, (417413/1000000)⟩, ⟨34, true, (188761/500000)⟩, ⟨347, true, (17663/100000)⟩, ⟨579, true, (23973/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [66, 62, 4, 16, 36], ⟨15, true, (2783/20000)⟩⟩, ⟨.polynomial 2, [6, 53, 66, 55, 39], ⟨346, true, (127833/1000000)⟩⟩, ⟨.polynomial 4, [7, 49, 22, 55, 32], ⟨48, true, (137511/1000000)⟩⟩, ⟨.polynomial 12, [7, 4, 55, 73, 68, 60, 36], ⟨16, true, (5869/25000)⟩⟩, ⟨.polynomial 14, [75, 56, 62, 8, 72, 58, 36], ⟨46, true, (78963/500000)⟩⟩, ⟨.polynomial 16, [70, 0, 3], ⟨34, true, (378759/1000000)⟩⟩, ⟨.polynomial 18, [71, 2, 58], ⟨13, true, (10519/25000)⟩⟩, ⟨.polynomial 21, [7, 22], ⟨59, true, (24689/200000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (24689/200000)⟩, ⟨13, true, (10519/25000)⟩, ⟨34, true, (378759/1000000)⟩, ⟨46, true, (78963/500000)⟩, ⟨16, true, (5869/25000)⟩, ⟨48, true, (137511/1000000)⟩, ⟨346, true, (127833/1000000)⟩, ⟨15, true, (2783/20000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [46, 60, 4, 73, 47, 7], ⟨56, false, (609871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [47, 61, 5, 74, 3, 63], ⟨346, true, (16001/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 62, 6, 75, 7, 63, 38], ⟨468, true, (52269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 61, 72, 76, 74, 17, 22], ⟨467, true, (2707/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [47, 60, 34, 75, 80, 70, 13], ⟨267, true, (61711/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 55, 23, 35, 10, 60, 2], ⟨478, true, (1277/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 4, 72, 73, 38, 17, 77], ⟨67, true, (5043/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [48, 44, 16, 74, 82, 17, 7], ⟨69, true, (11311/50000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (11311/50000)⟩, ⟨67, true, (5043/40000)⟩, ⟨478, true, (1277/12500)⟩, ⟨267, true, (61711/500000)⟩, ⟨467, true, (2707/25000)⟩, ⟨468, true, (52269/500000)⟩, ⟨346, true, (16001/125000)⟩, ⟨56, false, (609871/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 57, 4, 61, 62, 59, 16], ⟨579, true, (14989/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [43, 58, 59, 38, 72, 71, 7], ⟨347, true, (88341/500000)⟩⟩, ⟨.polynomial 24, [83, 13, 8], ⟨34, true, (189467/500000)⟩⟩, ⟨.polynomial 27, [84, 3, 68], ⟨39, true, (20611/50000)⟩⟩, ⟨.polynomial 29, [76, 7, 62], ⟨256, true, (154711/500000)⟩⟩, ⟨.polynomial 31, [63, 4, 61], ⟨569, true, (38239/125000)⟩⟩, ⟨.polynomial 32, [88, 84, 15, 14, 58], ⟨15, true, (13977/100000)⟩⟩, ⟨.polynomial 2, [4, 75, 88, 77, 61], ⟨346, true, (4001/31250)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (4001/31250)⟩, ⟨15, true, (13977/100000)⟩, ⟨569, true, (38239/125000)⟩, ⟨256, true, (154711/500000)⟩, ⟨39, true, (20611/50000)⟩, ⟨34, true, (189467/500000)⟩, ⟨347, true, (88341/500000)⟩, ⟨579, true, (14989/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, true, (4001/31250)⟩, ⟨15, true, (13977/100000)⟩, ⟨569, true, (38239/125000)⟩, ⟨256, true, (154711/500000)⟩, ⟨39, true, (20611/50000)⟩, ⟨34, true, (189467/500000)⟩, ⟨347, true, (88341/500000)⟩, ⟨67, true, (5043/40000)⟩, ⟨478, true, (1277/12500)⟩, ⟨56, false, (609871/1000000)⟩, ⟨13, true, (10519/25000)⟩, ⟨245, true, (77113/250000)⟩, ⟨45, true, (311403/1000000)⟩, ⟨157, true, (17919/125000)⟩, ⟨57, true, (125403/1000000)⟩, ⟨237, false, (121977/250000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨148, true, (1043/8000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 9, 10, 15, 17, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [5, 37, 12, 43, 21], ⟨48, true, (137793/1000000)⟩⟩, ⟨.polynomial 12, [11, 4, 43, 61, 56, 48, 25], ⟨16, true, (9447/40000)⟩⟩, ⟨.polynomial 14, [63, 44, 50, 12, 60, 46, 25], ⟨46, true, (79199/500000)⟩⟩, ⟨.polynomial 16, [58, 0, 3], ⟨34, true, (37943/100000)⟩⟩, ⟨.polynomial 18, [59, 2, 46], ⟨13, true, (16887/40000)⟩⟩, ⟨.polynomial 21, [7, 14], ⟨59, true, (123539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [34, 48, 4, 61, 35, 7], ⟨56, false, (609783/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 49, 5, 62, 3, 51], ⟨346, true, (64051/500000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (64051/500000)⟩, ⟨56, false, (609783/1000000)⟩, ⟨59, true, (123539/1000000)⟩, ⟨13, true, (16887/40000)⟩, ⟨34, true, (37943/100000)⟩, ⟨46, true, (79199/500000)⟩, ⟨16, true, (9447/40000)⟩, ⟨48, true, (137793/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 50, 6, 63, 7, 51, 27], ⟨468, true, (52289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [36, 49, 60, 64, 62, 15, 17], ⟨467, true, (108309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [35, 48, 24, 63, 68, 58, 13], ⟨267, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 43, 18, 25, 10, 48, 2], ⟨478, true, (25553/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [36, 32, 15, 61, 69, 16, 6], ⟨69, true, (227947/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 44, 3, 48, 49, 46, 15], ⟨579, true, (59959/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [31, 45, 46, 27, 59, 58, 6], ⟨347, true, (1767/10000)⟩⟩, ⟨.polynomial 27, [70, 2, 54], ⟨39, true, (413947/1000000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (413947/1000000)⟩, ⟨347, true, (1767/10000)⟩, ⟨579, true, (59959/500000)⟩, ⟨69, true, (227947/1000000)⟩, ⟨478, true, (25553/250000)⟩, ⟨267, true, (123433/1000000)⟩, ⟨467, true, (108309/1000000)⟩, ⟨468, true, (52289/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [62, 5, 48], ⟨256, true, (309433/1000000)⟩⟩, ⟨.polynomial 31, [49, 3, 47], ⟨569, true, (152959/500000)⟩⟩, ⟨.polynomial 32, [74, 70, 13, 12, 44], ⟨15, true, (140027/1000000)⟩⟩, ⟨.polynomial 12, [14, 2, 61, 79, 74, 66, 43], ⟨16, true, (118381/500000)⟩⟩, ⟨.polynomial 18, [75, 0, 62], ⟨13, true, (211381/500000)⟩⟩, ⟨.polynomial 21, [3, 14], ⟨59, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [50, 64, 2, 77, 51, 3], ⟨56, false, (609747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 63, 74, 78, 76, 8, 11], ⟨467, true, (108321/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (108321/1000000)⟩, ⟨56, false, (609747/1000000)⟩, ⟨59, true, (7723/62500)⟩, ⟨13, true, (211381/500000)⟩, ⟨16, true, (118381/500000)⟩, ⟨15, true, (140027/1000000)⟩, ⟨569, true, (152959/500000)⟩, ⟨256, true, (309433/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨467, true, (108321/1000000)⟩, ⟨56, false, (609747/1000000)⟩, ⟨59, true, (7723/62500)⟩, ⟨13, true, (211381/500000)⟩, ⟨569, true, (152959/500000)⟩, ⟨256, true, (309433/1000000)⟩, ⟨39, true, (413947/1000000)⟩, ⟨245, true, (77113/250000)⟩, ⟨45, true, (311403/1000000)⟩, ⟨57, true, (125403/1000000)⟩, ⟨237, false, (121977/250000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (166001407571509/251000000000000)⟩, ⟨39, false, (52504236289/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 6, 7, 8, 35, 36, 38, 39, 40, 41, 42, 44, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [17, 29, 9, 41, 46, 36, 5], ⟨267, true, (61717/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [17, 15, 6, 38, 46, 7, 3], ⟨69, true, (45733/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 24, 2, 28, 29, 26, 6], ⟨579, true, (119919/1000000)⟩⟩, ⟨.polynomial 27, [46, 1, 33], ⟨39, true, (82933/200000)⟩⟩, ⟨.polynomial 41, [41, 3, 35], ⟨237, true, (154717/500000)⟩⟩, ⟨.polynomial 29, [39, 4, 28], ⟨256, true, (154717/500000)⟩⟩, ⟨.polynomial 31, [29, 3, 27], ⟨569, true, (305919/1000000)⟩⟩, ⟨.polynomial 32, [51, 47, 10, 9, 25], ⟨15, true, (140129/1000000)⟩⟩]
def state20 : List Endpoint := [⟨15, true, (140129/1000000)⟩, ⟨569, true, (305919/1000000)⟩, ⟨256, true, (154717/500000)⟩, ⟨237, true, (154717/500000)⟩, ⟨39, true, (82933/200000)⟩, ⟨579, true, (119919/1000000)⟩, ⟨69, true, (45733/200000)⟩, ⟨267, true, (61717/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [43, 1, 2, 32, 20], ⟨259, true, (183221/1000000)⟩⟩, ⟨.polynomial 12, [12, 3, 41, 57, 52, 44, 25], ⟨16, true, (59251/250000)⟩⟩, ⟨.polynomial 18, [53, 0, 42], ⟨13, true, (105751/250000)⟩⟩, ⟨.polynomial 42, [27, 6, 45], ⟨357, false, (70111/200000)⟩⟩, ⟨.polynomial 21, [5, 13], ⟨59, true, (123579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [32, 45, 3, 56, 33, 5], ⟨56, false, (609733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [30, 28, 8, 51, 59, 10, 1], ⟨69, true, (114481/500000)⟩⟩, ⟨.polynomial 27, [58, 0, 45], ⟨39, true, (207481/500000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (207481/500000)⟩, ⟨69, true, (114481/500000)⟩, ⟨56, false, (609733/1000000)⟩, ⟨59, true, (123579/1000000)⟩, ⟨357, false, (70111/200000)⟩, ⟨13, true, (105751/250000)⟩, ⟨16, true, (59251/250000)⟩, ⟨259, true, (183221/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [60, 56, 5, 3, 34], ⟨15, true, (14017/100000)⟩⟩, ⟨.polynomial 12, [6, 11, 49, 65, 60, 52, 33], ⟨16, true, (14819/62500)⟩⟩, ⟨.polynomial 18, [61, 0, 50], ⟨13, true, (6611/15625)⟩⟩, ⟨.polynomial 21, [12, 5], ⟨59, true, (123583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,5, false⟩, [39, 52, 2, 63, 40, 3], ⟨56, false, (609727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [37, 35, 15, 58, 66, 5, 1], ⟨69, true, (57271/250000)⟩⟩, ⟨.polynomial 27, [65, 0, 52], ⟨39, true, (103771/250000)⟩⟩, ⟨.polynomial 12, [4, 17, 55, 71, 66, 58, 39], ⟨16, true, (47429/200000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (47429/200000)⟩, ⟨39, true, (103771/250000)⟩, ⟨69, true, (57271/250000)⟩, ⟨56, false, (609727/1000000)⟩, ⟨59, true, (123583/1000000)⟩, ⟨13, true, (6611/15625)⟩, ⟨16, true, (14819/62500)⟩, ⟨15, true, (14017/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (47429/200000)⟩, ⟨39, true, (103771/250000)⟩, ⟨56, false, (609727/1000000)⟩, ⟨357, false, (70111/200000)⟩, ⟨259, true, (183221/1000000)⟩, ⟨569, true, (305919/1000000)⟩, ⟨256, true, (154717/500000)⟩, ⟨237, true, (154717/500000)⟩, ⟨245, true, (77113/250000)⟩, ⟨45, true, (311403/1000000)⟩, ⟨237, false, (121977/250000)⟩, ⟨357, true, (172081/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 12, 15, 17, 18, 19, 31, 32, 34, 35, 38, 39, 40, 44, 45, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [34, 0, 23], ⟨13, true, (84629/200000)⟩⟩, ⟨.polynomial 21, [6, 3], ⟨59, true, (24717/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [16, 14, 8, 30, 37, 3, 0], ⟨69, true, (45827/200000)⟩⟩, ⟨.polynomial 27, [37, 0, 25], ⟨39, true, (83027/200000)⟩⟩, ⟨.polynomial 43, [10, 0, 9, 42, 8, 38, 19], ⟨269, true, (198457/1000000)⟩⟩, ⟨.polynomial 12, [4, 11, 28, 42, 39, 31, 19], ⟨16, true, (118581/500000)⟩⟩, ⟨.polynomial 18, [40, 0, 29], ⟨13, true, (211581/500000)⟩⟩, ⟨.polynomial 44, [35, 2, 29], ⟨239, true, (384457/1000000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (384457/1000000)⟩, ⟨13, true, (211581/500000)⟩, ⟨16, true, (118581/500000)⟩, ⟨269, true, (198457/1000000)⟩, ⟨39, true, (83027/200000)⟩, ⟨69, true, (45827/200000)⟩, ⟨59, true, (24717/200000)⟩, ⟨13, true, (84629/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [22, 19, 33, 15, 0, 12], ⟨279, true, (15347/125000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (15347/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-211581/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-154717/500000),[])]
def factor6 : Polynomial := [(-1,[2, 9]), (1,[1, 9]), ((121977/250000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-172081/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((70111/200000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-15347/125000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-154717/500000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-305919/1000000),[])]
def factor25 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (135745801/100000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-12072196051/25100000000),[1, 13]), ((220/251),[5, 12]), ((12072196051/25100000000),[1, 5]), ((-135745801/100000000),[5]), ((135745801/100000000),[13]), ((-135745801/100000000),[3, 12])]
def factor35 : Polynomial := [((688597/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (211581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((211581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (154717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((154717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, false, (121977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,7)) ≤ (((121977/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (172081/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((172081/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (70111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((70111/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (15347/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((15347/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (154717/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((154717/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (305919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((305919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (5553/10000) (3049/10000) (3049/10000) (135745801/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (5553/10000) (77113/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (77113/250000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨124, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨45, true, (311403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((311403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((233153/1000000),(132397/500000)), ((139023/1000000),(38543/250000)), ((413597/500000),(41891/50000)), ((799233/1000000),(208623/250000)), ((799233/1000000),(41891/50000)), ((160457/200000),(54251/62500)), ((547963/1000000),(146299/250000)), ((5093/31250),(220583/1000000)), ((146441/250000),(647897/1000000)), ((556331/1000000),(652463/1000000)), ((496349/500000),1), ((263801/1000000),(296317/1000000)), ((139023/1000000),(374597/1000000)), ((462603/500000),1)]

def box0 : Box := [((31/251),(78741/200000)), ((31/251),(36499/200000)), ((163501/200000),(220/251)), ((158277/250000),(220/251)), ((529671/1000000),(220/251)), ((121259/200000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((27447/125000),(713673/1000000)), ((378977/1000000),(156699/200000)), ((237331/250000),1), ((31/251),(91723/250000)), ((31/251),(527469/1000000)), ((351303/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(78741/200000)⟩, ⟨0,5,true,(121259/200000)⟩, ⟨1,1,false,(36499/200000)⟩, ⟨1,2,true,(163501/200000)⟩, ⟨2,3,true,(158277/250000)⟩, ⟨2,10,true,(237331/250000)⟩, ⟨2,11,false,(91723/250000)⟩, ⟨3,13,true,(351303/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(78741/200000)), ((31/251),(36499/200000)), ((163501/200000),(220/251)), ((158277/250000),(220/251)), ((529671/1000000),(220/251)), ((121259/200000),(220/251)), ((88279/250000),(161721/250000)), ((69229/500000),(208637/500000)), ((5349/20000),(352207/500000)), ((410941/1000000),(768347/1000000)), ((237331/250000),1), ((31/251),(91723/250000)), ((31/251),(527469/1000000)), ((191969/250000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(191969/250000)⟩, ⟨5,9,true,(410941/1000000)⟩, ⟨6,9,false,(768347/1000000)⟩, ⟨7,8,false,(352207/500000)⟩, ⟨8,8,true,(245793/1000000)⟩, ⟨9,8,true,(246281/1000000)⟩, ⟨10,8,true,(5349/20000)⟩, ⟨11,7,true,(69229/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((4543/31250),(91723/250000)), ((31/251),(36499/200000)), ((163501/200000),(220/251)), ((158277/250000),(220/251)), ((158277/250000),(220/251)), ((158277/250000),(220/251)), ((61147/125000),(161721/250000)), ((69229/500000),(291237/1000000)), ((76683/200000),(352207/500000)), ((410941/1000000),(768347/1000000)), ((237331/250000),1), ((31/251),(91723/250000)), ((31/251),(527469/1000000)), ((191969/250000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(291237/1000000)⟩, ⟨13,6,true,(92017/250000)⟩, ⟨14,8,true,(76683/200000)⟩, ⟨15,6,true,(61147/125000)⟩, ⟨16,5,true,(158277/250000)⟩, ⟨17,0,false,(91723/250000)⟩, ⟨18,4,true,(158277/250000)⟩, ⟨19,0,true,(4543/31250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((4543/31250),(91723/250000)), ((63601/500000),(36499/200000)), ((410601/500000),(849299/1000000)), ((779519/1000000),(220/251)), ((158277/250000),(220/251)), ((654979/1000000),(220/251)), ((61147/125000),(161721/250000)), ((69229/500000),(291237/1000000)), ((76683/200000),(352207/500000)), ((410941/1000000),(768347/1000000)), ((237331/250000),1), ((259379/1000000),(91723/250000)), ((63601/500000),(527469/1000000)), ((191969/250000),1)]
def cutGroup3 : List Cut := [⟨19,11,true,(4543/31250)⟩, ⟨20,1,true,(63601/500000)⟩, ⟨20,5,true,(654979/1000000)⟩, ⟨21,11,true,(259379/1000000)⟩, ⟨22,12,true,(63601/500000)⟩, ⟨1,2,true,(410601/500000)⟩, ⟨2,2,false,(849299/1000000)⟩, ⟨2,3,true,(779519/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((4543/31250),(91723/250000)), ((63601/500000),(36499/200000)), ((410601/500000),(849299/1000000)), ((779519/1000000),(220/251)), ((158277/250000),(853259/1000000)), ((654979/1000000),(871911/1000000)), ((61147/125000),(60777/100000)), ((69229/500000),(260209/1000000)), ((76683/200000),(352207/500000)), ((410941/1000000),(768347/1000000)), ((980217/1000000),1), ((259379/1000000),(178177/500000)), ((63601/500000),(7784/15625)), ((815407/1000000),1)]
def cutGroup4 : List Cut := [⟨2,10,true,(980217/1000000)⟩, ⟨2,11,false,(178177/500000)⟩, ⟨23,4,false,(853259/1000000)⟩, ⟨4,5,false,(871911/1000000)⟩, ⟨4,13,true,(815407/1000000)⟩, ⟨24,12,false,(7784/15625)⟩, ⟨25,6,false,(60777/100000)⟩, ⟨25,7,false,(260209/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((4543/31250),(91723/250000)), ((63601/500000),(36499/200000)), ((410601/500000),(849299/1000000)), ((779519/1000000),(220/251)), ((158277/250000),(853259/1000000)), ((654979/1000000),(871911/1000000)), ((512949/1000000),(60777/100000)), ((30169/200000),(260209/1000000)), ((463803/1000000),(678039/1000000)), ((96303/200000),(7639/10000)), ((980217/1000000),1), ((259379/1000000),(178177/500000)), ((63601/500000),(7784/15625)), ((815407/1000000),1)]
def cutGroup5 : List Cut := [⟨5,9,true,(428521/1000000)⟩, ⟨6,9,false,(7639/10000)⟩, ⟨7,8,false,(170061/250000)⟩, ⟨26,8,false,(678039/1000000)⟩, ⟨11,7,true,(30169/200000)⟩, ⟨27,9,true,(96303/200000)⟩, ⟨14,8,true,(463803/1000000)⟩, ⟨15,6,true,(512949/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4543/31250),(91723/250000)), ((63601/500000),(36499/200000)), ((410601/500000),(212043/250000)), ((779519/1000000),(27219/31250)), ((158277/250000),(212043/250000)), ((779519/1000000),(871911/1000000)), ((512949/1000000),(60777/100000)), ((30169/200000),(260209/1000000)), ((463803/1000000),(678039/1000000)), ((96303/200000),(7639/10000)), ((980217/1000000),1), ((259379/1000000),(351771/1000000)), ((63601/500000),(426367/1000000)), ((815407/1000000),1)]
def cutGroup6 : List Cut := [⟨16,3,false,(871911/1000000)⟩, ⟨16,5,true,(779519/1000000)⟩, ⟨28,4,false,(849299/1000000)⟩, ⟨29,2,false,(212043/250000)⟩, ⟨29,11,false,(351771/1000000)⟩, ⟨30,4,false,(212043/250000)⟩, ⟨31,3,false,(27219/31250)⟩, ⟨31,12,false,(426367/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((86391/500000),(72281/200000)), ((32041/250000),(36499/200000)), ((410601/500000),(212043/250000)), ((779519/1000000),(212043/250000)), ((779519/1000000),(212043/250000)), ((779519/1000000),(27219/31250)), ((512949/1000000),(60777/100000)), ((30169/200000),(260209/1000000)), ((463803/1000000),(678039/1000000)), ((96303/200000),(7639/10000)), ((980217/1000000),1), ((259379/1000000),(351771/1000000)), ((32041/250000),(426367/1000000)), ((4083/5000),1)]
def cutGroup7 : List Cut := [⟨32,5,false,(27219/31250)⟩, ⟨33,12,true,(32041/250000)⟩, ⟨17,0,false,(72281/200000)⟩, ⟨17,1,true,(32041/250000)⟩, ⟨18,3,false,(212043/250000)⟩, ⟨18,4,true,(779519/1000000)⟩, ⟨19,0,true,(86391/500000)⟩, ⟨34,13,true,(4083/5000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((86391/500000),(72281/200000)), ((66597/500000),(38543/250000)), ((413597/500000),(41891/50000)), ((799233/1000000),(208623/250000)), ((779519/1000000),(212043/250000)), ((779519/1000000),(27219/31250)), ((512949/1000000),(60777/100000)), ((30169/200000),(260209/1000000)), ((463803/1000000),(678039/1000000)), ((96303/200000),(7639/10000)), ((980217/1000000),1), ((130529/500000),(351771/1000000)), ((66597/500000),(426367/1000000)), ((4083/5000),1)]
def cutGroup8 : List Cut := [⟨20,1,true,(66597/500000)⟩, ⟨21,11,true,(130529/500000)⟩, ⟨35,3,false,(208623/250000)⟩, ⟨22,12,true,(66597/500000)⟩, ⟨1,1,false,(38543/250000)⟩, ⟨1,2,true,(413597/500000)⟩, ⟨2,2,false,(41891/50000)⟩, ⟨2,3,true,(799233/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((86391/500000),(72281/200000)), ((66597/500000),(38543/250000)), ((413597/500000),(41891/50000)), ((799233/1000000),(208623/250000)), ((779519/1000000),(839927/1000000)), ((779519/1000000),(868409/1000000)), ((512949/1000000),(146299/250000)), ((30169/200000),(260209/1000000)), ((463803/1000000),(678039/1000000)), ((96303/200000),(7639/10000)), ((496349/500000),1), ((130529/500000),(296317/1000000)), ((66597/500000),(209061/500000)), ((462603/500000),1)]
def cutGroup9 : List Cut := [⟨2,10,true,(496349/500000)⟩, ⟨2,11,false,(296317/1000000)⟩, ⟨23,4,false,(839927/1000000)⟩, ⟨3,13,true,(109393/125000)⟩, ⟨4,5,false,(868409/1000000)⟩, ⟨4,12,false,(209061/500000)⟩, ⟨4,13,true,(462603/500000)⟩, ⟨25,6,false,(146299/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((199063/1000000),(72281/200000)), ((66597/500000),(38543/250000)), ((413597/500000),(41891/50000)), ((799233/1000000),(208623/250000)), ((779519/1000000),(839927/1000000)), ((779519/1000000),(868409/1000000)), ((512949/1000000),(146299/250000)), ((5093/31250),(22573/100000)), ((146441/250000),(647897/1000000)), ((556331/1000000),(90619/125000)), ((496349/500000),1), ((130529/500000),(296317/1000000)), ((66597/500000),(209061/500000)), ((462603/500000),1)]
def cutGroup10 : List Cut := [⟨25,7,false,(22573/100000)⟩, ⟨6,9,false,(90619/125000)⟩, ⟨7,8,false,(667267/1000000)⟩, ⟨26,8,false,(647897/1000000)⟩, ⟨11,7,true,(5093/31250)⟩, ⟨27,9,true,(556331/1000000)⟩, ⟨12,0,true,(199063/1000000)⟩, ⟨14,8,true,(146441/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((199063/1000000),(72281/200000)), ((66597/500000),(38543/250000)), ((413597/500000),(41891/50000)), ((799233/1000000),(208623/250000)), ((779519/1000000),(41891/50000)), ((799233/1000000),(54251/62500)), ((547963/1000000),(146299/250000)), ((5093/31250),(220583/1000000)), ((146441/250000),(647897/1000000)), ((556331/1000000),(652463/1000000)), ((496349/500000),1), ((130529/500000),(296317/1000000)), ((139023/1000000),(374597/1000000)), ((462603/500000),1)]
def cutGroup11 : List Cut := [⟨14,9,false,(652463/1000000)⟩, ⟨15,6,true,(547963/1000000)⟩, ⟨15,7,false,(220583/1000000)⟩, ⟨16,5,true,(799233/1000000)⟩, ⟨28,4,false,(41891/50000)⟩, ⟨31,12,false,(374597/1000000)⟩, ⟨32,5,false,(54251/62500)⟩, ⟨33,12,true,(139023/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨17,0,false,(132397/500000)⟩, ⟨17,1,true,(139023/1000000)⟩, ⟨17,5,true,(160457/200000)⟩, ⟨18,4,true,(799233/1000000)⟩, ⟨19,0,true,(233153/1000000)⟩, ⟨19,11,true,(263801/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-198132224897/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-368027686609/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-53796907939/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1933007443/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-54336913379/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-3796716769/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-108007612663/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  exact ht7

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
      [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6919891959/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
      [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((82692818133/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 2) (W 6) (W 8)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmm
