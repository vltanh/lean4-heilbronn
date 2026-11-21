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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨469, false, (11653351101/15750250000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3160393301/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3545337031073/10040000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2071288247/2520040000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26010864349/31500500000))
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
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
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
    cap_seed hs (0,2,5) true (83259408399041/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((83259408399041/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3160393301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3160393301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3545337031073/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(-1,[246, 39]), (-1,[469, 23]), (1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 51, 45], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [56, 32, 53, 34, 13], ⟨346, true, (24879/200000)⟩⟩, ⟨.polynomial 2, [56, 33, 54, 34, 14], ⟨356, true, (173049/1000000)⟩⟩, ⟨.polynomial 3, [54, 41, 48, 45, 2], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 4, [45, 56, 29, 65, 44, 57, 18], ⟨126, true, (61103/500000)⟩⟩, ⟨.polynomial 5, [45, 55, 28, 66, 44, 57, 19], ⟨269, true, (47021/500000)⟩⟩, ⟨.polynomial 6, [59, 46, 37, 66, 58, 47, 14], ⟨16, true, (69211/500000)⟩⟩, ⟨.polynomial 7, [41, 64, 56, 50, 61, 47, 21], ⟨256, true, (123199/1000000)⟩⟩]
def state0 : List Endpoint := [⟨256, true, (123199/1000000)⟩, ⟨16, true, (69211/500000)⟩, ⟨269, true, (47021/500000)⟩, ⟨126, true, (61103/500000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨346, true, (24879/200000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 46, 42, 4, 57, 50, 21], ⟨247, true, (140771/1000000)⟩⟩, ⟨.polynomial 9, [70, 37, 63, 49, 68, 7, 16], ⟨46, true, (144197/1000000)⟩⟩, ⟨.polynomial 10, [51, 26, 34, 4, 1, 27, 10], ⟨127, true, (24023/250000)⟩⟩, ⟨.polynomial 11, [7, 56, 49], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 12, [64, 2, 10], ⟨34, true, (45199/125000)⟩⟩, ⟨.polynomial 13, [65, 6, 44], ⟨13, true, (162211/500000)⟩⟩, ⟨.polynomial 14, [57, 6, 11], ⟨235, true, (6082/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [30, 53, 60, 11, 69, 0], ⟨357, true, (37963/250000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (37963/250000)⟩, ⟨235, true, (6082/15625)⟩, ⟨13, true, (162211/500000)⟩, ⟨34, true, (45199/125000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (24023/250000)⟩, ⟨46, true, (144197/1000000)⟩, ⟨247, true, (140771/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [29, 13, 62, 68, 26, 18, 42], ⟨469, false, (90923/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [30, 14, 63, 69, 26, 18], ⟨569, false, (163683/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [30, 49, 11, 70, 5, 51], ⟨346, true, (125589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [31, 50, 12, 71, 68, 53, 48], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [32, 51, 13, 72, 31, 23], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [29, 2, 61, 64, 9, 75, 70], ⟨56, true, (67871/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [30, 3, 62, 65, 80, 8, 70], ⟨16, true, (151819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 4, 63, 66, 19, 74, 70], ⟨67, true, (60543/500000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (60543/500000)⟩, ⟨16, true, (151819/1000000)⟩, ⟨56, true, (67871/200000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (125589/1000000)⟩, ⟨569, false, (163683/250000)⟩, ⟨469, false, (90923/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [32, 5, 64, 67, 62, 8, 51], ⟨567, true, (25323/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [31, 49, 14, 16, 62, 51, 45], ⟨579, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [30, 0, 61, 64, 66, 6, 49], ⟨467, true, (61223/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 45, 0, 51, 53, 47, 46], ⟨579, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 44, 50, 1, 76, 5, 72], ⟨17, true, (124301/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [12, 45, 51, 2, 70, 24, 65], ⟨127, true, (38141/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [12, 46, 2, 5, 18, 87, 86], ⟨27, true, (6041/50000)⟩⟩, ⟨.polynomial 15, [61, 6], ⟨35, true, (350571/500000)⟩⟩]
def state3 : List Endpoint := [⟨35, true, (350571/500000)⟩, ⟨27, true, (6041/50000)⟩, ⟨127, true, (38141/250000)⟩, ⟨17, true, (124301/1000000)⟩, ⟨579, true, (29129/250000)⟩, ⟨467, true, (61223/500000)⟩, ⟨579, true, (22547/200000)⟩, ⟨567, true, (25323/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨35, true, (350571/500000)⟩, ⟨27, true, (6041/50000)⟩, ⟨127, true, (38141/250000)⟩, ⟨17, true, (124301/1000000)⟩, ⟨579, true, (29129/250000)⟩, ⟨467, true, (61223/500000)⟩, ⟨567, true, (25323/250000)⟩, ⟨67, true, (60543/500000)⟩, ⟨16, true, (151819/1000000)⟩, ⟨56, true, (67871/200000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (125589/1000000)⟩, ⟨46, true, (144197/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 22, 33, 34, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 68, 70, 72, 73, 75, 76, 77, 79, 81, 84, 88, 89, 90, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 16, [1, 44, 39], ⟨25, true, (15341/50000)⟩⟩, ⟨.polynomial 17, [48, 14, 13], ⟨34, true, (181393/500000)⟩⟩, ⟨.polynomial 18, [49, 10, 36], ⟨13, true, (337819/1000000)⟩⟩, ⟨.polynomial 19, [50, 10, 36], ⟨37, true, (153543/500000)⟩⟩, ⟨.polynomial 20, [49, 7, 34], ⟨14, true, (310301/1000000)⟩⟩, ⟨.polynomial 21, [35, 10, 31], ⟨146, true, (154223/500000)⟩⟩, ⟨.polynomial 22, [12, 10, 31], ⟨569, true, (38851/125000)⟩⟩, ⟨.polynomial 1, [5, 41, 54, 43, 28], ⟨346, true, (125757/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (125757/1000000)⟩, ⟨569, true, (38851/125000)⟩, ⟨146, true, (154223/500000)⟩, ⟨14, true, (310301/1000000)⟩, ⟨37, true, (153543/500000)⟩, ⟨13, true, (337819/1000000)⟩, ⟨34, true, (181393/500000)⟩, ⟨25, true, (15341/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 2, [8, 42, 55, 43, 29], ⟨356, true, (34811/200000)⟩⟩, ⟨.polynomial 7, [46, 58, 55, 51, 9, 49, 32], ⟨256, true, (124001/1000000)⟩⟩, ⟨.polynomial 23, [46, 59, 5, 52, 7, 50, 33], ⟨126, true, (33083/250000)⟩⟩, ⟨.polynomial 9, [62, 22, 11, 51, 10, 3, 28], ⟨46, true, (77899/500000)⟩⟩, ⟨.polynomial 12, [59, 0, 4], ⟨34, true, (74911/200000)⟩⟩, ⟨.polynomial 14, [55, 3, 4], ⟨235, true, (24441/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [38, 53, 58, 15, 14, 0], ⟨357, true, (76553/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [37, 6, 24, 62, 35, 30, 46], ⟨469, false, (727081/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (727081/1000000)⟩, ⟨357, true, (76553/500000)⟩, ⟨235, true, (24441/62500)⟩, ⟨34, true, (74911/200000)⟩, ⟨46, true, (77899/500000)⟩, ⟨126, true, (33083/250000)⟩, ⟨256, true, (124001/1000000)⟩, ⟨356, true, (34811/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [38, 7, 25, 63, 35, 30], ⟨569, false, (5237/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [38, 51, 25, 64, 4, 53], ⟨346, true, (25483/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 0, 58, 60, 17, 18, 64], ⟨56, true, (68771/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 1, 59, 61, 69, 16, 14], ⟨16, true, (158117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 2, 60, 62, 21, 16, 65], ⟨67, true, (128537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 3, 61, 63, 60, 6, 53], ⟨567, true, (101469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 50, 24, 61, 62, 33, 16], ⟨467, true, (126949/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 49, 0, 53, 54, 50, 16], ⟨579, true, (120537/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (120537/1000000)⟩, ⟨467, true, (126949/1000000)⟩, ⟨567, true, (101469/1000000)⟩, ⟨67, true, (128537/1000000)⟩, ⟨16, true, (158117/1000000)⟩, ⟨56, true, (68771/200000)⟩, ⟨346, true, (25483/200000)⟩, ⟨569, false, (5237/8000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 49, 53, 1, 19, 4, 67], ⟨17, true, (129123/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [9, 50, 54, 2, 66, 14, 63], ⟨127, true, (38471/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [9, 51, 2, 4, 25, 75, 74], ⟨27, true, (7711/62500)⟩⟩, ⟨.polynomial 15, [60, 5], ⟨35, true, (701319/1000000)⟩⟩, ⟨.polynomial 16, [1, 72, 67], ⟨25, true, (4834/15625)⟩⟩, ⟨.polynomial 17, [76, 17, 11], ⟨34, true, (376213/1000000)⟩⟩, ⟨.polynomial 18, [77, 10, 64], ⟨13, true, (344117/1000000)⟩⟩, ⟨.polynomial 19, [78, 10, 64], ⟨37, true, (314537/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (314537/1000000)⟩, ⟨13, true, (344117/1000000)⟩, ⟨34, true, (376213/1000000)⟩, ⟨25, true, (4834/15625)⟩, ⟨35, true, (701319/1000000)⟩, ⟨27, true, (7711/62500)⟩, ⟨127, true, (38471/250000)⟩, ⟨17, true, (129123/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [77, 7, 62], ⟨14, true, (315123/1000000)⟩⟩, ⟨.polynomial 21, [63, 10, 59], ⟨146, true, (312949/1000000)⟩⟩, ⟨.polynomial 22, [12, 10, 59], ⟨569, true, (157503/500000)⟩⟩, ⟨.polynomial 1, [5, 69, 82, 71, 56], ⟨346, true, (127649/1000000)⟩⟩, ⟨.polynomial 2, [8, 70, 83, 71, 57], ⟨356, true, (544/3125)⟩⟩, ⟨.polynomial 7, [74, 86, 83, 79, 9, 77, 60], ⟨256, true, (124021/1000000)⟩⟩, ⟨.polynomial 23, [74, 87, 5, 80, 7, 78, 61], ⟨126, true, (133581/1000000)⟩⟩, ⟨.polynomial 9, [90, 50, 11, 79, 10, 3, 56], ⟨46, true, (4907/31250)⟩⟩]
def state8 : List Endpoint := [⟨46, true, (4907/31250)⟩, ⟨126, true, (133581/1000000)⟩, ⟨256, true, (124021/1000000)⟩, ⟨356, true, (544/3125)⟩, ⟨346, true, (127649/1000000)⟩, ⟨569, true, (157503/500000)⟩, ⟨146, true, (312949/1000000)⟩, ⟨14, true, (315123/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨46, true, (4907/31250)⟩, ⟨126, true, (133581/1000000)⟩, ⟨256, true, (124021/1000000)⟩, ⟨356, true, (544/3125)⟩, ⟨346, true, (127649/1000000)⟩, ⟨569, true, (157503/500000)⟩, ⟨146, true, (312949/1000000)⟩, ⟨14, true, (315123/1000000)⟩, ⟨37, true, (314537/1000000)⟩, ⟨13, true, (344117/1000000)⟩, ⟨25, true, (4834/15625)⟩, ⟨35, true, (701319/1000000)⟩, ⟨27, true, (7711/62500)⟩, ⟨127, true, (38471/250000)⟩, ⟨16, true, (158117/1000000)⟩, ⟨56, true, (68771/200000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 20, 21, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [50, 0, 4], ⟨34, true, (377673/1000000)⟩⟩, ⟨.polynomial 14, [46, 3, 4], ⟨235, true, (391101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [30, 44, 49, 14, 13, 0], ⟨357, true, (76569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [29, 6, 18, 53, 27, 22, 38], ⟨469, false, (363529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [30, 7, 19, 54, 27, 22], ⟨569, false, (654623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [30, 43, 19, 55, 4, 45], ⟨346, true, (25571/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [28, 0, 49, 51, 16, 17, 55], ⟨56, true, (172197/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [29, 1, 50, 52, 60, 16, 14], ⟨16, true, (39921/250000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (39921/250000)⟩, ⟨56, true, (172197/500000)⟩, ⟨346, true, (25571/200000)⟩, ⟨569, false, (654623/1000000)⟩, ⟨469, false, (363529/500000)⟩, ⟨357, true, (76569/500000)⟩, ⟨235, true, (391101/1000000)⟩, ⟨34, true, (377673/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [30, 2, 51, 53, 20, 16, 56], ⟨67, true, (130101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [31, 3, 52, 54, 51, 6, 45], ⟨567, true, (50737/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [30, 42, 23, 52, 53, 27, 16], ⟨467, true, (6377/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 41, 0, 45, 46, 42, 16], ⟨579, true, (30267/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 41, 45, 1, 19, 4, 58], ⟨17, true, (64971/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [9, 42, 46, 2, 57, 14, 54], ⟨127, true, (77023/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [9, 43, 2, 4, 24, 66, 65], ⟨27, true, (123739/1000000)⟩⟩, ⟨.polynomial 15, [52, 5], ⟨35, true, (175331/250000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (175331/250000)⟩, ⟨27, true, (123739/1000000)⟩, ⟨127, true, (77023/500000)⟩, ⟨17, true, (64971/500000)⟩, ⟨579, true, (30267/250000)⟩, ⟨467, true, (6377/50000)⟩, ⟨567, true, (50737/500000)⟩, ⟨67, true, (130101/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [1, 63, 58], ⟨25, true, (309739/1000000)⟩⟩, ⟨.polynomial 17, [67, 17, 11], ⟨34, true, (377879/1000000)⟩⟩, ⟨.polynomial 18, [68, 10, 56], ⟨13, true, (86421/250000)⟩⟩, ⟨.polynomial 19, [69, 10, 56], ⟨37, true, (316101/1000000)⟩⟩, ⟨.polynomial 20, [68, 7, 54], ⟨14, true, (157971/500000)⟩⟩, ⟨.polynomial 21, [55, 10, 51], ⟨146, true, (15677/50000)⟩⟩, ⟨.polynomial 22, [12, 10, 51], ⟨569, true, (157771/500000)⟩⟩, ⟨.polynomial 1, [5, 61, 73, 63, 48], ⟨346, true, (31971/250000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (31971/250000)⟩, ⟨569, true, (157771/500000)⟩, ⟨146, true, (15677/50000)⟩, ⟨14, true, (157971/500000)⟩, ⟨37, true, (316101/1000000)⟩, ⟨13, true, (86421/250000)⟩, ⟨34, true, (377879/1000000)⟩, ⟨25, true, (309739/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [8, 62, 74, 63, 49], ⟨356, true, (174081/1000000)⟩⟩, ⟨.polynomial 23, [65, 77, 4, 70, 6, 68, 52], ⟨126, true, (133849/1000000)⟩⟩, ⟨.polynomial 9, [80, 43, 10, 69, 9, 2, 47], ⟨46, true, (157183/1000000)⟩⟩, ⟨.polynomial 12, [77, 0, 3], ⟨34, true, (378067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [54, 3, 21, 78, 52, 47, 63], ⟨469, false, (145411/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [54, 67, 21, 79, 1, 69], ⟨346, true, (12791/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 0, 73, 75, 83, 11, 9], ⟨16, true, (160021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 1, 74, 76, 16, 11, 79], ⟨67, true, (65197/500000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (65197/500000)⟩, ⟨16, true, (160021/1000000)⟩, ⟨346, true, (12791/100000)⟩, ⟨469, false, (145411/200000)⟩, ⟨34, true, (378067/1000000)⟩, ⟨46, true, (157183/1000000)⟩, ⟨126, true, (133849/1000000)⟩, ⟨356, true, (174081/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨67, true, (65197/500000)⟩, ⟨16, true, (160021/1000000)⟩, ⟨346, true, (12791/100000)⟩, ⟨469, false, (145411/200000)⟩, ⟨46, true, (157183/1000000)⟩, ⟨126, true, (133849/1000000)⟩, ⟨569, true, (157771/500000)⟩, ⟨146, true, (15677/50000)⟩, ⟨14, true, (157971/500000)⟩, ⟨25, true, (309739/1000000)⟩, ⟨35, true, (175331/250000)⟩, ⟨127, true, (77023/500000)⟩, ⟨567, true, (50737/500000)⟩, ⟨569, false, (654623/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 9, 10, 11, 15, 16, 18, 22, 27, 48, 49, 52, 53, 54, 57, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [16, 24, 11, 32, 33, 15, 7], ⟨467, true, (127617/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 23, 0, 27, 28, 24, 7], ⟨579, true, (7571/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 23, 27, 1, 10, 3, 38], ⟨17, true, (13009/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 24, 28, 2, 37, 8, 34], ⟨127, true, (154081/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [17, 25, 2, 16, 13, 45, 44], ⟨27, true, (123791/1000000)⟩⟩, ⟨.polynomial 16, [0, 42, 37], ⟨25, true, (309791/1000000)⟩⟩, ⟨.polynomial 17, [45, 10, 8], ⟨34, true, (378093/1000000)⟩⟩, ⟨.polynomial 18, [46, 8, 36], ⟨13, true, (346021/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (346021/1000000)⟩, ⟨34, true, (378093/1000000)⟩, ⟨25, true, (309791/1000000)⟩, ⟨27, true, (123791/1000000)⟩, ⟨127, true, (154081/1000000)⟩, ⟨17, true, (13009/100000)⟩, ⟨579, true, (7571/62500)⟩, ⟨467, true, (127617/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [47, 8, 36], ⟨37, true, (158197/500000)⟩⟩, ⟨.polynomial 20, [47, 6, 35], ⟨14, true, (31609/100000)⟩⟩, ⟨.polynomial 21, [36, 9, 32], ⟨146, true, (313617/1000000)⟩⟩, ⟨.polynomial 22, [23, 9, 32], ⟨569, true, (31561/100000)⟩⟩, ⟨.polynomial 1, [5, 41, 51, 42, 31], ⟨346, true, (63957/500000)⟩⟩, ⟨.polynomial 23, [43, 54, 3, 48, 5, 46, 33], ⟨126, true, (8369/62500)⟩⟩, ⟨.polynomial 9, [56, 29, 24, 47, 8, 1, 31], ⟨46, true, (39301/250000)⟩⟩, ⟨.polynomial 12, [54, 0, 2], ⟨34, true, (189059/500000)⟩⟩]
def state14 : List Endpoint := [⟨34, true, (189059/500000)⟩, ⟨46, true, (39301/250000)⟩, ⟨126, true, (8369/62500)⟩, ⟨346, true, (63957/500000)⟩, ⟨569, true, (31561/100000)⟩, ⟨146, true, (313617/1000000)⟩, ⟨14, true, (31609/100000)⟩, ⟨37, true, (158197/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 45, 17, 55, 0, 46], ⟨346, true, (127917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 0, 50, 52, 12, 8, 55], ⟨67, true, (65223/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 42, 14, 50, 51, 33, 7], ⟨467, true, (31907/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 41, 0, 45, 46, 42, 7], ⟨579, true, (15143/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [23, 41, 45, 1, 54, 6, 51], ⟨127, true, (19261/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [34, 42, 1, 33, 15, 62, 61], ⟨27, true, (61899/500000)⟩⟩, ⟨.polynomial 16, [0, 59, 54], ⟨25, true, (154899/500000)⟩⟩, ⟨.polynomial 17, [62, 8, 6], ⟨34, true, (378121/1000000)⟩⟩]
def state15 : List Endpoint := [⟨34, true, (378121/1000000)⟩, ⟨25, true, (154899/500000)⟩, ⟨27, true, (61899/500000)⟩, ⟨127, true, (19261/125000)⟩, ⟨579, true, (15143/125000)⟩, ⟨467, true, (31907/250000)⟩, ⟨67, true, (65223/500000)⟩, ⟨346, true, (127917/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨34, true, (378121/1000000)⟩, ⟨25, true, (154899/500000)⟩, ⟨27, true, (61899/500000)⟩, ⟨127, true, (19261/125000)⟩, ⟨579, true, (15143/125000)⟩, ⟨467, true, (31907/250000)⟩, ⟨67, true, (65223/500000)⟩, ⟨567, true, (50737/500000)⟩, ⟨569, false, (654623/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 59, 62, 63, 64, 65] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [27, 6, 20], ⟨37, true, (158223/500000)⟩⟩, ⟨.polynomial 21, [19, 6, 16], ⟨146, true, (78407/250000)⟩⟩, ⟨.polynomial 22, [9, 6, 16], ⟨569, true, (157809/500000)⟩⟩, ⟨.polynomial 1, [3, 24, 30, 25, 16], ⟨346, true, (63959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [16, 0, 28, 29, 6, 3, 30], ⟨67, true, (26091/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [16, 22, 8, 28, 29, 15, 3], ⟨467, true, (12763/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 21, 0, 24, 25, 22, 3], ⟨579, true, (24229/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [15, 21, 0, 14, 8, 36, 35], ⟨27, true, (123799/1000000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (123799/1000000)⟩, ⟨579, true, (24229/200000)⟩, ⟨467, true, (12763/100000)⟩, ⟨67, true, (26091/200000)⟩, ⟨346, true, (63959/500000)⟩, ⟨569, true, (157809/500000)⟩, ⟨146, true, (78407/250000)⟩, ⟨37, true, (158223/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [35, 3, 28], ⟨37, true, (63291/200000)⟩⟩, ⟨.polynomial 22, [16, 2, 23], ⟨569, true, (315619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [22, 6, 34, 35, 2, 1, 36], ⟨67, true, (16307/125000)⟩⟩, ⟨.polynomial 19, [38, 0, 31], ⟨37, true, (39557/125000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (39557/125000)⟩, ⟨67, true, (16307/125000)⟩, ⟨569, true, (315619/1000000)⟩, ⟨37, true, (63291/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-315619/1000000),[])]
def factor1 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-50737/500000),[])]
def factor2 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-39557/125000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨569, true, (315619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((315619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (50737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((50737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (39557/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((39557/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(481621/1000000)), ((31/251),(232729/500000)), ((22613/40000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((27447/125000),(694503/1000000)), ((386691/1000000),(156699/200000)), ((732679/1000000),1), ((31/251),(31657/55000)), ((31/251),(258201/500000)), ((702049/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(258201/500000)⟩, ⟨1,8,false,(140801/200000)⟩, ⟨2,8,false,(694503/1000000)⟩, ⟨3,9,true,(386691/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppm.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  exact coordinate_bounds p hbox hs hstate17


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmp
