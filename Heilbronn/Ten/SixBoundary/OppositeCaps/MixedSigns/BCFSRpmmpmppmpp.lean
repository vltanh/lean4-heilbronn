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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmp

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-707406948337/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1650023905067/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4458473355511/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 1 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3427159969933/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 5 6 8 false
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

def seeds : List Endpoint := [⟨469, false, (11653351101/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23389461/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3160393301/31500500000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3545337031073/10040000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (12517911839/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((12517911839/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2071288247/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2071288247/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23389461/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23389461/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26010864349/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26010864349/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26209061981/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26209061981/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141558251/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141558251/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52147493001/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52147493001/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (83259408399041/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((83259408399041/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3449520288403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3449520288403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3160393301/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3160393301/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26810539/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26810539/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3545337031073/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 3 4 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 0 2 4 false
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(1,[256, 38]), (-1,[568, 23]), (-1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 5 8
def clause : Clause := [[(1,[35, 278]), (-1,[358, 27]), (-1,[58, 237]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 8 0 3 1 6
def clause : Clause := [[(-1,[13, 268]), (-1,[136, 28]), (1,[16, 238]), (-1,[36, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 8 0 3 1 6
def clause : Clause := [[(1,[13, 568]), (-1,[136, 58]), (-1,[16, 358]), (-1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,5,4,8,3) false (1681/1600)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,3,5,7⟩
def clause : Clause := [[(-1,[23, 57]), (-1,[25, 37]), (1,[27, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,3,4,5⟩
def clause : Clause := [[(-1,[23, 45]), (1,[24, 35]), (-1,[25, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(-1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (6,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(1,[35, 16]), (-1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 0 2 5 6
def clause : Clause := [[(-1,[25, 679]), (-1,[256, 79]), (1,[56, 279]), (-1,[26, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 0 3 7 8
def clause : Clause := [[(-1,[37, 268]), (-1,[378, 26]), (-1,[78, 236]), (1,[38, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 5 4 8 3 false (417/1000) (38/125) (38/125) (1681/1600) (by decide +kernel) (by norm_num)
      (square_floor hs (2,5,4) false (417/1000) (5489635651/31500500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,5,4) false (5489635651/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmp.Stage0.terminalBox 2 5 4 true
              [(1,[3, 4]), (-1,[1, 3]), (-1,[]), (1,[1])] ((-5489635651/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 68, 62], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [21, 70, 45], ⟨16, false, (47399/100000)⟩⟩, ⟨.polynomial 2, [80, 63, 78, 69, 23], ⟨28, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [62, 56, 59, 58, 16], ⟨128, true, (32903/125000)⟩⟩, ⟨.polynomial 4, [75, 50, 71, 52, 26], ⟨358, true, (23921/200000)⟩⟩, ⟨.polynomial 5, [77, 49, 74, 52, 25], ⟨346, true, (24879/200000)⟩⟩, ⟨.polynomial 6, [77, 50, 75, 51, 26], ⟨356, true, (173049/1000000)⟩⟩, ⟨.polynomial 7, [79, 45, 72, 53, 15], ⟨48, true, (126173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (126173/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨346, true, (24879/200000)⟩, ⟨358, true, (23921/200000)⟩, ⟨128, true, (32903/125000)⟩, ⟨28, true, (29603/250000)⟩, ⟨16, false, (47399/100000)⟩, ⟨357, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 46, 54, 49, 16], ⟨148, true, (1043/8000)⟩⟩, ⟨.polynomial 9, [72, 4, 70, 2, 30], ⟨568, true, (18631/200000)⟩⟩, ⟨.polynomial 10, [80, 40, 70, 55, 25], ⟨139, true, (114571/1000000)⟩⟩, ⟨.polynomial 11, [79, 63, 73, 68, 10], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [9, 7, 73, 68, 31], ⟨258, true, (163133/1000000)⟩⟩, ⟨.polynomial 13, [68, 82, 49, 91, 67, 83, 35], ⟨126, true, (61103/500000)⟩⟩, ⟨.polynomial 14, [4, 92, 63, 85, 1, 83, 33], ⟨256, true, (78351/500000)⟩⟩, ⟨.polynomial 15, [0, 81, 43, 93, 66, 84, 36], ⟨269, true, (54543/500000)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (54543/500000)⟩, ⟨256, true, (78351/500000)⟩, ⟨126, true, (61103/500000)⟩, ⟨258, true, (163133/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (114571/1000000)⟩, ⟨568, true, (18631/200000)⟩, ⟨148, true, (1043/8000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 65, 11, 90, 77, 74, 35], ⟨256, true, (18017/100000)⟩⟩, ⟨.polynomial 17, [64, 66, 8, 75, 63, 3, 19], ⟨246, true, (105433/1000000)⟩⟩, ⟨.polynomial 18, [90, 70, 66, 6, 83, 75, 39], ⟨247, true, (140771/1000000)⟩⟩, ⟨.polynomial 19, [14, 7, 80, 76, 86, 71, 40], ⟨278, true, (132449/1000000)⟩⟩, ⟨.polynomial 20, [90, 69, 64, 17, 89, 16, 31], ⟨16, true, (70879/500000)⟩⟩, ⟨.polynomial 21, [90, 1, 64, 18, 89, 70, 32], ⟨67, true, (113697/1000000)⟩⟩, ⟨.polynomial 22, [100, 62, 93, 4, 98, 16, 34], ⟨46, true, (19457/125000)⟩⟩, ⟨.polynomial 23, [67, 84, 2, 18, 92, 54, 43], ⟨568, true, (50107/500000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (50107/500000)⟩, ⟨46, true, (19457/125000)⟩, ⟨67, true, (113697/1000000)⟩, ⟨16, true, (70879/500000)⟩, ⟨278, true, (132449/1000000)⟩, ⟨247, true, (140771/1000000)⟩, ⟨246, true, (105433/1000000)⟩, ⟨256, true, (18017/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [102, 0, 95, 73, 100, 66, 36], ⟨68, true, (2651/20000)⟩⟩, ⟨.polynomial 25, [80, 49, 60, 9, 6, 50, 25], ⟨127, true, (97983/1000000)⟩⟩, ⟨.polynomial 26, [14, 88, 78], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [96, 4, 21], ⟨34, true, (373051/1000000)⟩⟩, ⟨.polynomial 28, [49, 97, 21], ⟨56, false, (305223/500000)⟩⟩, ⟨.polynomial 29, [98, 8, 73], ⟨13, true, (163879/500000)⟩⟩, ⟨.polynomial 30, [99, 8, 73], ⟨37, true, (299697/1000000)⟩⟩, ⟨.polynomial 31, [100, 6, 73], ⟨38, true, (6371/20000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (6371/20000)⟩, ⟨37, true, (299697/1000000)⟩, ⟨13, true, (163879/500000)⟩, ⟨56, false, (305223/500000)⟩, ⟨34, true, (373051/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (97983/1000000)⟩, ⟨68, true, (2651/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94, 10, 61], ⟨56, true, (299697/1000000)⟩⟩, ⟨.polynomial 33, [91, 15, 27], ⟨234, true, (80707/250000)⟩⟩, ⟨.polynomial 34, [92, 17, 27], ⟨235, true, (446219/1000000)⟩⟩, ⟨.polynomial 35, [106, 54], ⟨58, true, (311399/1000000)⟩⟩, ⟨.polynomial 36, [5, 55], ⟨78, true, (67237/500000)⟩⟩, ⟨.polynomial 37, [65, 8], ⟨59, true, (56257/500000)⟩⟩, ⟨.polynomial 38, [4], ⟨123, true, (80707/250000)⟩⟩, ⟨.polynomial 39, [], ⟨23, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨123, true, (80707/250000)⟩, ⟨59, true, (56257/500000)⟩, ⟨78, true, (67237/500000)⟩, ⟨58, true, (311399/1000000)⟩, ⟨235, true, (446219/1000000)⟩, ⟨234, true, (80707/250000)⟩, ⟨56, true, (299697/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨23, false, (249/1000)⟩, ⟨123, true, (80707/250000)⟩, ⟨59, true, (56257/500000)⟩, ⟨78, true, (67237/500000)⟩, ⟨58, true, (311399/1000000)⟩, ⟨235, true, (446219/1000000)⟩, ⟨56, true, (299697/1000000)⟩, ⟨38, true, (6371/20000)⟩, ⟨37, true, (299697/1000000)⟩, ⟨13, true, (163879/500000)⟩, ⟨56, false, (305223/500000)⟩, ⟨34, true, (373051/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨127, true, (97983/1000000)⟩, ⟨16, true, (70879/500000)⟩, ⟨246, true, (105433/1000000)⟩, ⟨27, true, (102863/1000000)⟩, ⟨139, true, (114571/1000000)⟩, ⟨148, true, (1043/8000)⟩, ⟨48, true, (126173/1000000)⟩, ⟨356, true, (173049/1000000)⟩, ⟨358, true, (23921/200000)⟩, ⟨16, false, (47399/100000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨25, false, (83259408399041/125500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 19, 22, 28, 29, 31, 32, 33, 35, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 95, 96, 98, 100, 102, 104, 105, 109, 111, 113, 114, 115, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [46, 70, 75, 18, 79, 7], ⟨357, true, (79919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [45, 23, 9, 79, 40, 31, 58], ⟨469, false, (9091/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,9, true⟩, [46, 24, 10, 80, 39, 29], ⟨569, false, (163683/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [47, 2, 78, 13, 87, 17], ⟨27, true, (108637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 3, 79, 14, 78, 23, 55], ⟨179, true, (11911/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 0,2, true⟩, [48, 68, 21, 83, 7, 5], ⟨26, false, (106957/500000)⟩⟩]
def state5 : List Endpoint := [⟨26, false, (106957/500000)⟩, ⟨179, true, (11911/125000)⟩, ⟨27, true, (108637/1000000)⟩, ⟨569, false, (163683/250000)⟩, ⟨469, false, (9091/12500)⟩, ⟨357, true, (79919/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [49, 69, 22, 84, 19, 72], ⟨346, true, (127203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [50, 70, 23, 85, 84, 74, 67], ⟨456, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,1, true⟩, [51, 71, 24, 86, 48, 39], ⟨146, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [52, 72, 25, 87, 47, 38], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 73, 26, 88, 16, 33, 62], ⟨568, true, (164987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 4, 28, 84, 93, 22, 87], ⟨16, true, (156711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [48, 5, 29, 85, 15, 83], ⟨126, true, (1972/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [47, 74, 81, 86, 96, 26, 34], ⟨46, true, (189339/1000000)⟩⟩]
def state6 : List Endpoint := [⟨46, true, (189339/1000000)⟩, ⟨126, true, (1972/15625)⟩, ⟨16, true, (156711/1000000)⟩, ⟨568, true, (164987/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (127203/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [48, 75, 82, 87, 28, 93, 20], ⟨56, true, (47579/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [49, 76, 83, 88, 11, 25, 20], ⟨67, true, (77589/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [50, 77, 84, 89, 87, 82, 36], ⟨146, true, (37717/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [51, 78, 85, 90, 87, 16, 66], ⟨567, true, (53671/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 71, 33, 88, 35, 10, 1], ⟨467, true, (66143/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 67, 0, 75, 76, 70, 69], ⟨579, true, (29129/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [18, 67, 74, 1, 91, 7, 89], ⟨127, true, (30617/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [18, 68, 1, 3, 35, 102, 101], ⟨27, true, (6041/50000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (6041/50000)⟩, ⟨127, true, (30617/200000)⟩, ⟨579, true, (29129/250000)⟩, ⟨467, true, (66143/500000)⟩, ⟨567, true, (53671/500000)⟩, ⟨146, true, (37717/125000)⟩, ⟨67, true, (77589/500000)⟩, ⟨56, true, (47579/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (6041/50000)⟩, ⟨127, true, (30617/200000)⟩, ⟨579, true, (29129/250000)⟩, ⟨467, true, (66143/500000)⟩, ⟨567, true, (53671/500000)⟩, ⟨67, true, (77589/500000)⟩, ⟨56, true, (47579/125000)⟩, ⟨46, true, (189339/1000000)⟩, ⟨16, true, (156711/1000000)⟩, ⟨568, true, (164987/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨346, true, (127203/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨179, true, (11911/125000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨59, true, (56257/500000)⟩, ⟨235, true, (446219/1000000)⟩, ⟨38, true, (6371/20000)⟩, ⟨56, false, (305223/500000)⟩, ⟨148, true, (1043/8000)⟩, ⟨16, false, (47399/100000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 26, 29, 31, 34, 42, 46, 47, 48, 50, 52, 54, 55, 56, 57, 60, 61, 63, 64, 65, 66, 67, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [67, 35], ⟨58, true, (78141/200000)⟩⟩, ⟨.polynomial 43, [20, 31], ⟨258, true, (262143/1000000)⟩⟩, ⟨.polynomial 44, [62, 26], ⟨128, true, (314037/1000000)⟩⟩, ⟨.polynomial 45, [54, 7], ⟨35, true, (88399/125000)⟩⟩, ⟨.polynomial 46, [4, 68, 63], ⟨25, true, (15341/50000)⟩⟩, ⟨.polynomial 47, [71, 12, 18], ⟨34, true, (204771/500000)⟩⟩, ⟨.polynomial 1, [72, 14, 58], ⟨13, true, (342711/1000000)⟩⟩, ⟨.polynomial 48, [73, 12, 58], ⟨37, true, (170589/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (170589/500000)⟩, ⟨13, true, (342711/1000000)⟩, ⟨34, true, (204771/500000)⟩, ⟨25, true, (15341/50000)⟩, ⟨35, true, (88399/125000)⟩, ⟨128, true, (314037/1000000)⟩, ⟨258, true, (262143/1000000)⟩, ⟨58, true, (78141/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [67, 9, 51], ⟨125, true, (67817/200000)⟩⟩, ⟨.polynomial 50, [12, 53, 48], ⟨469, true, (159143/500000)⟩⟩, ⟨.polynomial 51, [14, 12, 49], ⟨569, true, (158429/500000)⟩⟩, ⟨.polynomial 52, [82, 75, 6, 3, 48], ⟨27, true, (64649/500000)⟩⟩, ⟨.polynomial 2, [83, 11, 7, 32, 49], ⟨28, true, (30593/200000)⟩⟩, ⟨.polynomial 53, [9, 76, 6, 31, 47], ⟨15, true, (125391/1000000)⟩⟩, ⟨.polynomial 4, [10, 68, 34, 70, 52], ⟨358, true, (31747/250000)⟩⟩, ⟨.polynomial 5, [9, 67, 81, 70, 51], ⟨346, true, (26469/200000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (26469/200000)⟩, ⟨358, true, (31747/250000)⟩, ⟨15, true, (125391/1000000)⟩, ⟨28, true, (30593/200000)⟩, ⟨27, true, (64649/500000)⟩, ⟨569, true, (158429/500000)⟩, ⟨469, true, (159143/500000)⟩, ⟨125, true, (67817/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [12, 68, 82, 69, 52], ⟨356, true, (43727/250000)⟩⟩, ⟨.polynomial 10, [10, 58, 80, 70, 49], ⟨139, true, (123549/1000000)⟩⟩, ⟨.polynomial 54, [38, 66, 17, 72, 44], ⟨48, true, (28981/200000)⟩⟩, ⟨.polynomial 14, [28, 90, 76, 15, 17, 85, 54], ⟨256, true, (3741/20000)⟩⟩, ⟨.polynomial 55, [73, 88, 6, 82, 13, 0, 57], ⟨126, true, (143109/1000000)⟩⟩, ⟨.polynomial 16, [17, 78, 6, 89, 20, 83, 56], ⟨256, true, (201983/1000000)⟩⟩, ⟨.polynomial 17, [77, 79, 44, 84, 76, 1, 47], ⟨246, true, (108251/1000000)⟩⟩, ⟨.polynomial 20, [16, 80, 75, 10, 89, 20, 53], ⟨16, true, (173747/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (173747/1000000)⟩, ⟨246, true, (108251/1000000)⟩, ⟨256, true, (201983/1000000)⟩, ⟨126, true, (143109/1000000)⟩, ⟨256, true, (3741/20000)⟩, ⟨48, true, (28981/200000)⟩, ⟨139, true, (123549/1000000)⟩, ⟨356, true, (43727/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 24, [95, 33, 20, 81, 19, 74, 55], ⟨68, true, (29123/200000)⟩⟩, ⟨.polynomial 56, [85, 64, 4, 69, 2, 40, 36], ⟨279, true, (49541/500000)⟩⟩, ⟨.polynomial 57, [40, 47, 4], ⟨25, false, (622377/1000000)⟩⟩, ⟨.polynomial 26, [15, 91, 86], ⟨25, true, (157649/500000)⟩⟩, ⟨.polynomial 27, [94, 35, 12], ⟨34, true, (103671/250000)⟩⟩, ⟨.polynomial 28, [66, 95, 12], ⟨56, false, (608587/1000000)⟩⟩, ⟨.polynomial 29, [96, 6, 82], ⟨13, true, (359747/1000000)⟩⟩, ⟨.polynomial 31, [97, 6, 81], ⟨38, true, (66323/200000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (66323/200000)⟩, ⟨13, true, (359747/1000000)⟩, ⟨56, false, (608587/1000000)⟩, ⟨34, true, (103671/250000)⟩, ⟨25, true, (157649/500000)⟩, ⟨25, false, (622377/1000000)⟩, ⟨279, true, (49541/500000)⟩, ⟨68, true, (29123/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [94, 10, 15], ⟨235, true, (469891/1000000)⟩⟩, ⟨.polynomial 36, [25, 68], ⟨78, true, (153087/1000000)⟩⟩, ⟨.polynomial 37, [23, 4], ⟨59, true, (128357/1000000)⟩⟩, ⟨.polynomial 58, [2, 65], ⟨258, true, (8463/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [9, 95, 100, 24, 32, 3], ⟨357, true, (10993/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [10, 96, 101, 25, 36, 1], ⟨578, true, (98849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [75, 21, 44, 104, 71, 65, 85], ⟨469, false, (726873/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [76, 2, 103, 31, 110, 11], ⟨27, true, (66299/500000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (66299/500000)⟩, ⟨469, false, (726873/1000000)⟩, ⟨578, true, (98849/1000000)⟩, ⟨357, true, (10993/62500)⟩, ⟨258, true, (8463/31250)⟩, ⟨59, true, (128357/1000000)⟩, ⟨78, true, (153087/1000000)⟩, ⟨235, true, (469891/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (66299/500000)⟩, ⟨469, false, (726873/1000000)⟩, ⟨578, true, (98849/1000000)⟩, ⟨357, true, (10993/62500)⟩, ⟨59, true, (128357/1000000)⟩, ⟨78, true, (153087/1000000)⟩, ⟨38, true, (66323/200000)⟩, ⟨13, true, (359747/1000000)⟩, ⟨56, false, (608587/1000000)⟩, ⟨34, true, (103671/250000)⟩, ⟨25, true, (157649/500000)⟩, ⟨279, true, (49541/500000)⟩, ⟨16, true, (173747/1000000)⟩, ⟨246, true, (108251/1000000)⟩, ⟨256, true, (201983/1000000)⟩, ⟨126, true, (143109/1000000)⟩, ⟨48, true, (28981/200000)⟩, ⟨139, true, (123549/1000000)⟩, ⟨358, true, (31747/250000)⟩, ⟨569, true, (158429/500000)⟩, ⟨469, true, (159143/500000)⟩, ⟨125, true, (67817/200000)⟩, ⟨37, true, (170589/500000)⟩, ⟨35, true, (88399/125000)⟩, ⟨58, true, (78141/200000)⟩, ⟨579, true, (29129/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 25, 29, 30, 31, 32, 36, 39, 42, 50, 51, 52, 54, 56, 57, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 3, 71, 22, 70, 17, 48], ⟨179, true, (96241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [44, 60, 13, 74, 10, 63], ⟨346, true, (13307/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [45, 61, 14, 75, 26, 20, 51], ⟨568, true, (22683/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [40, 60, 67, 72, 79, 12, 19], ⟨46, true, (104483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [41, 61, 68, 73, 14, 27, 28], ⟨56, true, (415571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [42, 62, 69, 74, 5, 27, 10], ⟨67, true, (181751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [43, 63, 70, 75, 27, 66, 55], ⟨156, true, (33/100)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [44, 64, 71, 76, 73, 10, 9], ⟨567, true, (112041/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (112041/1000000)⟩, ⟨156, true, (33/100)⟩, ⟨67, true, (181751/1000000)⟩, ⟨56, true, (415571/1000000)⟩, ⟨46, true, (104483/500000)⟩, ⟨568, true, (22683/125000)⟩, ⟨346, true, (13307/100000)⟩, ⟨179, true, (96241/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [43, 33, 19, 74, 21, 36, 28], ⟨467, true, (69541/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 56, 0, 62, 63, 57, 28], ⟨579, true, (60651/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [11, 56, 61, 1, 77, 25, 75], ⟨127, true, (155281/1000000)⟩⟩, ⟨.polynomial 42, [34, 53], ⟨58, true, (99533/250000)⟩⟩, ⟨.polynomial 45, [70, 4], ⟨35, true, (711891/1000000)⟩⟩, ⟨.polynomial 46, [13, 84, 79], ⟨25, true, (159299/500000)⟩⟩, ⟨.polynomial 47, [87, 10, 12], ⟨34, true, (108759/250000)⟩⟩, ⟨.polynomial 59, [59, 88, 10], ⟨356, false, (91981/250000)⟩⟩]
def state14 : List Endpoint := [⟨356, false, (91981/250000)⟩, ⟨34, true, (108759/250000)⟩, ⟨25, true, (159299/500000)⟩, ⟨35, true, (711891/1000000)⟩, ⟨58, true, (99533/250000)⟩, ⟨127, true, (155281/1000000)⟩, ⟨579, true, (60651/500000)⟩, ⟨467, true, (69541/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [89, 10, 74], ⟨37, true, (367751/1000000)⟩⟩, ⟨.polynomial 49, [83, 6, 67], ⟨125, true, (341281/1000000)⟩⟩, ⟨.polynomial 50, [9, 69, 64], ⟨469, true, (162541/500000)⟩⟩, ⟨.polynomial 51, [11, 9, 65], ⟨569, true, (326343/1000000)⟩⟩, ⟨.polynomial 60, [97, 92, 6, 5, 64], ⟨24, true, (93867/500000)⟩⟩, ⟨.polynomial 52, [98, 92, 7, 4, 65], ⟨27, true, (71771/500000)⟩⟩, ⟨.polynomial 53, [9, 92, 29, 26, 63], ⟨15, true, (135071/1000000)⟩⟩, ⟨.polynomial 4, [10, 84, 29, 86, 68], ⟨358, true, (64733/500000)⟩⟩]
def state15 : List Endpoint := [⟨358, true, (64733/500000)⟩, ⟨15, true, (135071/1000000)⟩, ⟨27, true, (71771/500000)⟩, ⟨24, true, (93867/500000)⟩, ⟨569, true, (326343/1000000)⟩, ⟨469, true, (162541/500000)⟩, ⟨125, true, (341281/1000000)⟩, ⟨37, true, (367751/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 5, [9, 83, 97, 86, 67], ⟨346, true, (67969/500000)⟩⟩, ⟨.polynomial 6, [12, 84, 98, 85, 68], ⟨356, true, (17557/100000)⟩⟩, ⟨.polynomial 61, [99, 19, 21, 85, 10], ⟨16, true, (188457/1000000)⟩⟩, ⟨.polynomial 54, [33, 82, 15, 88, 60], ⟨48, true, (37273/250000)⟩⟩, ⟨.polynomial 62, [10, 101, 21, 105, 42, 35, 72], ⟨126, true, (154127/1000000)⟩⟩, ⟨.polynomial 63, [14, 93, 90, 103, 1, 98, 71], ⟨246, true, (55829/500000)⟩⟩, ⟨.polynomial 16, [17, 94, 6, 104, 18, 99, 72], ⟨256, true, (25549/125000)⟩⟩, ⟨.polynomial 24, [108, 28, 18, 95, 17, 88, 69], ⟨68, true, (29937/200000)⟩⟩]
def state16 : List Endpoint := [⟨68, true, (29937/200000)⟩, ⟨256, true, (25549/125000)⟩, ⟨246, true, (55829/500000)⟩, ⟨126, true, (154127/1000000)⟩, ⟨48, true, (37273/250000)⟩, ⟨16, true, (188457/1000000)⟩, ⟨356, true, (17557/100000)⟩, ⟨346, true, (67969/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨68, true, (29937/200000)⟩, ⟨256, true, (25549/125000)⟩, ⟨246, true, (55829/500000)⟩, ⟨126, true, (154127/1000000)⟩, ⟨48, true, (37273/250000)⟩, ⟨16, true, (188457/1000000)⟩, ⟨356, true, (17557/100000)⟩, ⟨346, true, (67969/500000)⟩, ⟨358, true, (64733/500000)⟩, ⟨15, true, (135071/1000000)⟩, ⟨27, true, (71771/500000)⟩, ⟨24, true, (93867/500000)⟩, ⟨569, true, (326343/1000000)⟩, ⟨469, true, (162541/500000)⟩, ⟨37, true, (367751/1000000)⟩, ⟨35, true, (711891/1000000)⟩, ⟨58, true, (99533/250000)⟩, ⟨579, true, (60651/500000)⟩, ⟨567, true, (112041/1000000)⟩, ⟨67, true, (181751/1000000)⟩, ⟨56, true, (415571/1000000)⟩, ⟨46, true, (104483/500000)⟩, ⟨179, true, (96241/1000000)⟩, ⟨56, false, (608587/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 22, 24, 26, 27, 28, 31, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 64, [9, 44, 5, 17, 20, 22, 24], ⟨79, true, (52193/500000)⟩⟩, ⟨.polynomial 56, [65, 45, 4, 49, 3, 23, 26], ⟨279, true, (101061/1000000)⟩⟩, ⟨.polynomial 57, [29, 25, 3], ⟨25, false, (618109/1000000)⟩⟩, ⟨.polynomial 26, [13, 71, 66], ⟨25, true, (164771/500000)⟩⟩, ⟨.polynomial 27, [74, 25, 11], ⟨34, true, (27369/62500)⟩⟩, ⟨.polynomial 28, [47, 75, 11], ⟨56, false, (24317/40000)⟩⟩, ⟨.polynomial 29, [76, 11, 62], ⟨13, true, (374457/1000000)⟩⟩, ⟨.polynomial 31, [77, 7, 61], ⟨38, true, (67137/200000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (67137/200000)⟩, ⟨13, true, (374457/1000000)⟩, ⟨56, false, (24317/40000)⟩, ⟨34, true, (27369/62500)⟩, ⟨25, true, (164771/500000)⟩, ⟨25, false, (618109/1000000)⟩, ⟨279, true, (101061/1000000)⟩, ⟨79, true, (52193/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [74, 9, 14], ⟨235, true, (236481/500000)⟩⟩, ⟨.polynomial 36, [23, 49], ⟨78, true, (16501/100000)⟩⟩, ⟨.polynomial 37, [22, 4], ⟨59, true, (132411/1000000)⟩⟩, ⟨.polynomial 65, [30, 41], ⟨167, true, (97539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [9, 75, 80, 22, 27, 3], ⟨357, true, (178271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [55, 19, 33, 83, 6, 22], ⟨16, true, (2998/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [56, 1, 82, 28, 87, 10], ⟨27, true, (148133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [56, 71, 1, 85, 10, 74], ⟨346, true, (68171/500000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (68171/500000)⟩, ⟨27, true, (148133/1000000)⟩, ⟨16, true, (2998/15625)⟩, ⟨357, true, (178271/1000000)⟩, ⟨167, true, (97539/1000000)⟩, ⟨59, true, (132411/1000000)⟩, ⟨78, true, (16501/100000)⟩, ⟨235, true, (236481/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 72, 2, 86, 32, 24, 62], ⟨568, true, (184291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [11, 35, 36, 85, 33, 0], ⟨578, true, (1587/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [53, 72, 79, 84, 29, 13, 22], ⟨46, true, (54839/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [54, 73, 80, 85, 15, 34, 35], ⟨56, true, (6661/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [55, 74, 81, 86, 5, 34, 10], ⟨67, true, (198879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [56, 75, 82, 87, 84, 8, 3], ⟨567, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [55, 39, 20, 85, 24, 48, 35], ⟨467, true, (35637/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 11, 0, 73, 74, 68, 35], ⟨579, true, (122501/1000000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (122501/1000000)⟩, ⟨467, true, (35637/250000)⟩, ⟨567, true, (22627/200000)⟩, ⟨67, true, (198879/1000000)⟩, ⟨56, true, (6661/15625)⟩, ⟨46, true, (54839/250000)⟩, ⟨578, true, (1587/15625)⟩, ⟨568, true, (184291/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 42, [39, 64], ⟨58, true, (400777/1000000)⟩⟩, ⟨.polynomial 45, [80, 3], ⟨35, true, (142597/200000)⟩⟩, ⟨.polynomial 46, [11, 94, 89], ⟨25, true, (334133/1000000)⟩⟩, ⟨.polynomial 47, [97, 8, 11], ⟨34, true, (224349/500000)⟩⟩, ⟨.polynomial 1, [98, 14, 84], ⟨13, true, (23617/62500)⟩⟩, ⟨.polynomial 48, [99, 8, 84], ⟨37, true, (384879/1000000)⟩⟩, ⟨.polynomial 50, [7, 78, 74], ⟨469, true, (82137/250000)⟩⟩, ⟨.polynomial 51, [9, 7, 75], ⟨569, true, (82159/250000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (82159/250000)⟩, ⟨469, true, (82137/250000)⟩, ⟨37, true, (384879/1000000)⟩, ⟨13, true, (23617/62500)⟩, ⟨34, true, (224349/500000)⟩, ⟨25, true, (334133/1000000)⟩, ⟨35, true, (142597/200000)⟩, ⟨58, true, (400777/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨569, true, (82159/250000)⟩, ⟨469, true, (82137/250000)⟩, ⟨37, true, (384879/1000000)⟩, ⟨13, true, (23617/62500)⟩, ⟨34, true, (224349/500000)⟩, ⟨25, true, (334133/1000000)⟩, ⟨35, true, (142597/200000)⟩, ⟨58, true, (400777/1000000)⟩, ⟨579, true, (122501/1000000)⟩, ⟨567, true, (22627/200000)⟩, ⟨67, true, (198879/1000000)⟩, ⟨56, true, (6661/15625)⟩, ⟨46, true, (54839/250000)⟩, ⟨568, true, (184291/1000000)⟩, ⟨59, true, (132411/1000000)⟩, ⟨38, true, (67137/200000)⟩, ⟨56, false, (24317/40000)⟩, ⟨79, true, (52193/500000)⟩, ⟨256, true, (25549/125000)⟩, ⟨15, true, (135071/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 21, 24, 26, 31, 33, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [69, 65, 5, 4, 38], ⟨24, true, (200653/1000000)⟩⟩, ⟨.polynomial 52, [70, 65, 6, 3, 39], ⟨27, true, (156589/1000000)⟩⟩, ⟨.polynomial 66, [5, 13, 68, 21, 40], ⟨16, true, (99059/500000)⟩⟩, ⟨.polynomial 53, [9, 66, 6, 17, 38], ⟨15, true, (13983/100000)⟩⟩, ⟨.polynomial 4, [10, 58, 19, 60, 43], ⟨358, true, (32549/250000)⟩⟩, ⟨.polynomial 5, [9, 57, 71, 60, 42], ⟨346, true, (137863/1000000)⟩⟩, ⟨.polynomial 6, [12, 58, 72, 59, 43], ⟨356, true, (43931/250000)⟩⟩, ⟨.polynomial 54, [22, 55, 14, 61, 34], ⟨48, true, (2351/15625)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (2351/15625)⟩, ⟨356, true, (43931/250000)⟩, ⟨346, true, (137863/1000000)⟩, ⟨358, true, (32549/250000)⟩, ⟨15, true, (13983/100000)⟩, ⟨16, true, (99059/500000)⟩, ⟨27, true, (156589/1000000)⟩, ⟨24, true, (200653/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [12, 65, 62, 75, 0, 70, 44], ⟨246, true, (114137/1000000)⟩⟩, ⟨.polynomial 55, [62, 76, 5, 71, 12, 27, 47], ⟨126, true, (159621/1000000)⟩⟩, ⟨.polynomial 16, [16, 67, 5, 77, 17, 72, 46], ⟨256, true, (205129/1000000)⟩⟩, ⟨.polynomial 24, [80, 24, 17, 68, 16, 61, 43], ⟨68, true, (19011/125000)⟩⟩, ⟨.polynomial 67, [17, 52, 1, 29, 79, 20, 28], ⟨279, true, (52539/500000)⟩⟩, ⟨.polynomial 57, [36, 29, 2], ⟨25, false, (61671/100000)⟩⟩, ⟨.polynomial 26, [12, 78, 73], ⟨25, true, (342589/1000000)⟩⟩, ⟨.polynomial 27, [81, 27, 9], ⟨34, true, (450219/1000000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (450219/1000000)⟩, ⟨25, true, (342589/1000000)⟩, ⟨25, false, (61671/100000)⟩, ⟨279, true, (52539/500000)⟩, ⟨68, true, (19011/125000)⟩, ⟨256, true, (205129/1000000)⟩, ⟨126, true, (159621/1000000)⟩, ⟨246, true, (114137/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [54, 82, 9], ⟨56, false, (607771/1000000)⟩⟩, ⟨.polynomial 29, [83, 14, 69], ⟨13, true, (192059/500000)⟩⟩, ⟨.polynomial 31, [84, 6, 68], ⟨38, true, (42261/125000)⟩⟩, ⟨.polynomial 34, [81, 8, 12], ⟨235, true, (473853/1000000)⟩⟩, ⟨.polynomial 36, [22, 56], ⟨78, true, (21587/125000)⟩⟩, ⟨.polynomial 37, [21, 4], ⟨59, true, (133391/1000000)⟩⟩, ⟨.polynomial 65, [32, 48], ⟨167, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [9, 82, 87, 21, 29, 3], ⟨357, true, (7159/40000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (7159/40000)⟩, ⟨167, true, (106731/1000000)⟩, ⟨59, true, (133391/1000000)⟩, ⟨78, true, (21587/125000)⟩, ⟨235, true, (473853/1000000)⟩, ⟨38, true, (42261/125000)⟩, ⟨13, true, (192059/500000)⟩, ⟨56, false, (607771/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [62, 17, 35, 90, 6, 20], ⟨16, true, (201661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [63, 18, 36, 91, 59, 53, 72], ⟨469, false, (181661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [64, 2, 90, 28, 95, 11], ⟨27, true, (80151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [64, 79, 2, 93, 11, 82], ⟨346, true, (138077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 80, 3, 94, 35, 23, 70], ⟨568, true, (46297/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 38, 39, 93, 36, 0], ⟨578, true, (5147/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [61, 80, 87, 92, 29, 14, 22], ⟨46, true, (112777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [62, 81, 88, 93, 16, 37, 38], ⟨56, true, (217277/500000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (217277/500000)⟩, ⟨46, true, (112777/500000)⟩, ⟨578, true, (5147/50000)⟩, ⟨568, true, (46297/250000)⟩, ⟨346, true, (138077/1000000)⟩, ⟨27, true, (80151/500000)⟩, ⟨469, false, (181661/250000)⟩, ⟨16, true, (201661/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [63, 82, 89, 94, 5, 34, 11], ⟨67, true, (211151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [64, 83, 90, 95, 92, 9, 3], ⟨567, true, (113581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [63, 42, 21, 93, 25, 56, 35], ⟨467, true, (144983/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [56, 12, 0, 81, 82, 76, 35], ⟨579, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [10, 76, 80, 1, 96, 26, 94], ⟨127, true, (78707/500000)⟩⟩, ⟨.polynomial 42, [43, 73], ⟨58, true, (401393/1000000)⟩⟩, ⟨.polynomial 45, [89, 4], ⟨35, true, (713431/1000000)⟩⟩, ⟨.polynomial 46, [12, 103, 98], ⟨25, true, (173151/500000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (173151/500000)⟩, ⟨35, true, (713431/1000000)⟩, ⟨58, true, (401393/1000000)⟩, ⟨127, true, (78707/500000)⟩, ⟨579, true, (122791/1000000)⟩, ⟨467, true, (144983/1000000)⟩, ⟨567, true, (113581/1000000)⟩, ⟨67, true, (211151/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨25, true, (173151/500000)⟩, ⟨35, true, (713431/1000000)⟩, ⟨58, true, (401393/1000000)⟩, ⟨127, true, (78707/500000)⟩, ⟨579, true, (122791/1000000)⟩, ⟨467, true, (144983/1000000)⟩, ⟨567, true, (113581/1000000)⟩, ⟨67, true, (211151/1000000)⟩, ⟨56, true, (217277/500000)⟩, ⟨46, true, (112777/500000)⟩, ⟨568, true, (46297/250000)⟩, ⟨346, true, (138077/1000000)⟩, ⟨16, true, (201661/1000000)⟩, ⟨167, true, (106731/1000000)⟩, ⟨59, true, (133391/1000000)⟩, ⟨38, true, (42261/125000)⟩, ⟨56, false, (607771/1000000)⟩, ⟨256, true, (205129/1000000)⟩, ⟨15, true, (13983/100000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 21, 23, 29, 36, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [64, 9, 11], ⟨34, true, (456631/1000000)⟩⟩, ⟨.polynomial 1, [65, 13, 51], ⟨13, true, (387661/1000000)⟩⟩, ⟨.polynomial 48, [66, 9, 51], ⟨37, true, (397151/1000000)⟩⟩, ⟨.polynomial 68, [47, 8, 16], ⟨146, true, (172357/500000)⟩⟩, ⟨.polynomial 51, [10, 8, 42], ⟨569, true, (82343/250000)⟩⟩, ⟨.polynomial 60, [72, 68, 5, 4, 41], ⟨24, true, (210017/1000000)⟩⟩, ⟨.polynomial 52, [73, 68, 6, 3, 42], ⟨27, true, (166781/1000000)⟩⟩, ⟨.polynomial 66, [5, 15, 71, 25, 43], ⟨16, true, (207033/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (207033/1000000)⟩, ⟨27, true, (166781/1000000)⟩, ⟨24, true, (210017/1000000)⟩, ⟨569, true, (82343/250000)⟩, ⟨146, true, (172357/500000)⟩, ⟨37, true, (397151/1000000)⟩, ⟨13, true, (387661/1000000)⟩, ⟨34, true, (456631/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [9, 69, 6, 22, 41], ⟨15, true, (28379/200000)⟩⟩, ⟨.polynomial 4, [10, 61, 24, 63, 46], ⟨358, true, (32651/250000)⟩⟩, ⟨.polynomial 5, [9, 60, 74, 63, 45], ⟨346, true, (138981/1000000)⟩⟩, ⟨.polynomial 6, [12, 61, 75, 62, 46], ⟨356, true, (175787/1000000)⟩⟩, ⟨.polynomial 54, [27, 58, 14, 64, 38], ⟨48, true, (151081/1000000)⟩⟩, ⟨.polynomial 63, [12, 68, 65, 78, 0, 73, 47], ⟨246, true, (115547/1000000)⟩⟩, ⟨.polynomial 55, [65, 79, 5, 74, 12, 31, 50], ⟨126, true, (162449/1000000)⟩⟩, ⟨.polynomial 16, [16, 70, 5, 80, 17, 75, 49], ⟨256, true, (205371/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (205371/1000000)⟩, ⟨126, true, (162449/1000000)⟩, ⟨246, true, (115547/1000000)⟩, ⟨48, true, (151081/1000000)⟩, ⟨356, true, (175787/1000000)⟩, ⟨346, true, (138981/1000000)⟩, ⟨358, true, (32651/250000)⟩, ⟨15, true, (28379/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 24, [83, 26, 17, 71, 16, 64, 46], ⟨68, true, (153757/1000000)⟩⟩, ⟨.polynomial 57, [39, 33, 1], ⟨25, false, (308157/500000)⟩⟩, ⟨.polynomial 26, [11, 80, 75], ⟨25, true, (352781/1000000)⟩⟩, ⟨.polynomial 27, [83, 28, 8], ⟨34, true, (91507/200000)⟩⟩, ⟨.polynomial 28, [56, 84, 8], ⟨56, false, (151927/250000)⟩⟩, ⟨.polynomial 69, [57, 18, 83], ⟨357, false, (48293/125000)⟩⟩, ⟨.polynomial 29, [86, 14, 72], ⟨13, true, (393033/1000000)⟩⟩, ⟨.polynomial 31, [87, 6, 71], ⟨38, true, (339757/1000000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (339757/1000000)⟩, ⟨13, true, (393033/1000000)⟩, ⟨357, false, (48293/125000)⟩, ⟨56, false, (151927/250000)⟩, ⟨34, true, (91507/200000)⟩, ⟨25, true, (352781/1000000)⟩, ⟨25, false, (308157/500000)⟩, ⟨68, true, (153757/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [84, 8, 12], ⟨235, true, (237079/500000)⟩⟩, ⟨.polynomial 36, [22, 59], ⟨78, true, (89101/500000)⟩⟩, ⟨.polynomial 37, [21, 5], ⟨59, true, (13371/100000)⟩⟩, ⟨.polynomial 65, [34, 52], ⟨167, true, (113317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [10, 85, 90, 21, 29, 3], ⟨357, true, (179203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [65, 17, 37, 93, 6, 20], ⟨16, true, (52479/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [66, 18, 38, 94, 62, 57, 75], ⟨469, false, (363301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [67, 2, 93, 28, 98, 12], ⟨27, true, (169717/1000000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (169717/1000000)⟩, ⟨469, false, (363301/500000)⟩, ⟨16, true, (52479/250000)⟩, ⟨357, true, (179203/1000000)⟩, ⟨167, true, (113317/1000000)⟩, ⟨59, true, (13371/100000)⟩, ⟨78, true, (89101/500000)⟩, ⟨235, true, (237079/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [67, 82, 2, 96, 12, 85], ⟨346, true, (34777/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 83, 3, 97, 35, 23, 73], ⟨568, true, (185567/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 40, 41, 96, 36, 0], ⟨578, true, (51709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [64, 83, 90, 95, 29, 15, 22], ⟨46, true, (114743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [65, 84, 91, 96, 17, 37, 38], ⟨56, true, (2203/5000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [66, 85, 92, 97, 5, 34, 11], ⟨67, true, (11017/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [67, 86, 93, 98, 95, 9, 3], ⟨567, true, (28433/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [67, 80, 42, 96, 25, 60, 35], ⟨467, true, (147051/1000000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (147051/1000000)⟩, ⟨567, true, (28433/250000)⟩, ⟨67, true, (11017/50000)⟩, ⟨56, true, (2203/5000)⟩, ⟨46, true, (114743/500000)⟩, ⟨578, true, (51709/500000)⟩, ⟨568, true, (185567/1000000)⟩, ⟨346, true, (34777/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (147051/1000000)⟩, ⟨567, true, (28433/250000)⟩, ⟨67, true, (11017/50000)⟩, ⟨56, true, (2203/5000)⟩, ⟨46, true, (114743/500000)⟩, ⟨568, true, (185567/1000000)⟩, ⟨346, true, (34777/250000)⟩, ⟨27, true, (169717/1000000)⟩, ⟨469, false, (363301/500000)⟩, ⟨16, true, (52479/250000)⟩, ⟨167, true, (113317/1000000)⟩, ⟨59, true, (13371/100000)⟩, ⟨235, true, (237079/500000)⟩, ⟨38, true, (339757/1000000)⟩, ⟨357, false, (48293/125000)⟩, ⟨56, false, (151927/250000)⟩, ⟨25, false, (308157/500000)⟩, ⟨256, true, (205371/1000000)⟩, ⟨126, true, (162449/1000000)⟩, ⟨246, true, (115547/1000000)⟩, ⟨15, true, (28379/200000)⟩, ⟨569, true, (82343/250000)⟩, ⟨35, true, (713431/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 22, 24, 25, 26, 31, 35, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 10, 0, 47, 48, 43, 21], ⟨579, true, (30721/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [9, 43, 46, 1, 62, 19, 60], ⟨127, true, (157779/1000000)⟩⟩, ⟨.polynomial 42, [24, 40], ⟨58, true, (100411/250000)⟩⟩, ⟨.polynomial 45, [55, 4], ⟨35, true, (356791/500000)⟩⟩, ⟨.polynomial 46, [11, 69, 64], ⟨25, true, (355717/1000000)⟩⟩, ⟨.polynomial 47, [71, 9, 11], ⟨34, true, (230797/500000)⟩⟩, ⟨.polynomial 1, [72, 15, 59], ⟨13, true, (98979/250000)⟩⟩, ⟨.polynomial 48, [73, 9, 59], ⟨37, true, (20317/50000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (20317/50000)⟩, ⟨13, true, (98979/250000)⟩, ⟨34, true, (230797/500000)⟩, ⟨25, true, (355717/1000000)⟩, ⟨35, true, (356791/500000)⟩, ⟨58, true, (100411/250000)⟩, ⟨127, true, (157779/1000000)⟩, ⟨579, true, (30721/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [71, 27, 14], ⟨234, true, (69531/200000)⟩⟩, ⟨.polynomial 68, [56, 9, 19], ⟨146, true, (44171/125000)⟩⟩, ⟨.polynomial 51, [11, 9, 52], ⟨569, true, (20601/62500)⟩⟩, ⟨.polynomial 52, [80, 76, 6, 3, 51], ⟨27, true, (174777/1000000)⟩⟩, ⟨.polynomial 66, [5, 15, 78, 32, 52], ⟨16, true, (53519/250000)⟩⟩, ⟨.polynomial 53, [9, 77, 6, 24, 50], ⟨15, true, (143387/1000000)⟩⟩, ⟨.polynomial 4, [10, 69, 27, 71, 55], ⟨358, true, (13087/100000)⟩⟩, ⟨.polynomial 5, [9, 68, 81, 71, 54], ⟨346, true, (873/6250)⟩⟩]
def state32 : List Endpoint := [⟨346, true, (873/6250)⟩, ⟨358, true, (13087/100000)⟩, ⟨15, true, (143387/1000000)⟩, ⟨16, true, (53519/250000)⟩, ⟨27, true, (174777/1000000)⟩, ⟨569, true, (20601/62500)⟩, ⟨146, true, (44171/125000)⟩, ⟨234, true, (69531/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [12, 69, 82, 70, 55], ⟨356, true, (2747/15625)⟩⟩, ⟨.polynomial 71, [13, 77, 82, 29, 33], ⟨357, true, (89613/500000)⟩⟩, ⟨.polynomial 10, [11, 61, 82, 72, 53], ⟨139, true, (65523/500000)⟩⟩, ⟨.polynomial 54, [32, 68, 16, 74, 49], ⟨48, true, (151473/1000000)⟩⟩, ⟨.polynomial 63, [14, 78, 75, 87, 0, 83, 58], ⟨246, true, (11643/100000)⟩⟩, ⟨.polynomial 55, [75, 88, 7, 84, 14, 38, 61], ⟨126, true, (20581/125000)⟩⟩, ⟨.polynomial 16, [18, 80, 7, 89, 19, 85, 60], ⟨256, true, (205481/1000000)⟩⟩, ⟨.polynomial 72, [92, 73, 14, 88, 17, 83, 37], ⟨24, true, (217187/1000000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (217187/1000000)⟩, ⟨256, true, (205481/1000000)⟩, ⟨126, true, (20581/125000)⟩, ⟨246, true, (11643/100000)⟩, ⟨48, true, (151473/1000000)⟩, ⟨139, true, (65523/500000)⟩, ⟨357, true, (89613/500000)⟩, ⟨356, true, (2747/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [17, 23, 5, 89, 88, 6, 61], ⟨157, true, (18631/200000)⟩⟩, ⟨.polynomial 24, [94, 30, 21, 83, 20, 76, 59], ⟨68, true, (30997/200000)⟩⟩, ⟨.polynomial 57, [52, 41, 3], ⟨25, false, (616141/1000000)⟩⟩, ⟨.polynomial 26, [15, 92, 87], ⟨25, true, (360777/1000000)⟩⟩, ⟨.polynomial 27, [94, 32, 12], ⟨34, true, (231083/500000)⟩⟩, ⟨.polynomial 28, [69, 95, 12], ⟨56, false, (607687/1000000)⟩⟩, ⟨.polynomial 69, [70, 22, 95], ⟨357, false, (75431/200000)⟩⟩, ⟨.polynomial 29, [97, 18, 84], ⟨13, true, (100019/250000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (100019/250000)⟩, ⟨357, false, (75431/200000)⟩, ⟨56, false, (607687/1000000)⟩, ⟨34, true, (231083/500000)⟩, ⟨25, true, (360777/1000000)⟩, ⟨25, false, (616141/1000000)⟩, ⟨68, true, (30997/200000)⟩, ⟨157, true, (18631/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [98, 6, 83], ⟨38, true, (68197/200000)⟩⟩, ⟨.polynomial 34, [96, 10, 16], ⟨235, true, (474289/1000000)⟩⟩, ⟨.polynomial 36, [26, 72], ⟨78, true, (7293/40000)⟩⟩, ⟨.polynomial 37, [24, 5], ⟨59, true, (16727/125000)⟩⟩, ⟨.polynomial 65, [38, 65], ⟨167, true, (118249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [10, 97, 102, 25, 33, 3], ⟨357, true, (5603/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [78, 21, 41, 104, 6, 24], ⟨16, true, (108163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [79, 22, 42, 105, 75, 70, 87], ⟨469, false, (181643/250000)⟩⟩]
def state35 : List Endpoint := [⟨469, false, (181643/250000)⟩, ⟨16, true, (108163/500000)⟩, ⟨357, true, (5603/31250)⟩, ⟨167, true, (118249/1000000)⟩, ⟨59, true, (16727/125000)⟩, ⟨78, true, (7293/40000)⟩, ⟨235, true, (474289/1000000)⟩, ⟨38, true, (68197/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨469, false, (181643/250000)⟩, ⟨16, true, (108163/500000)⟩, ⟨357, true, (5603/31250)⟩, ⟨167, true, (118249/1000000)⟩, ⟨59, true, (16727/125000)⟩, ⟨78, true, (7293/40000)⟩, ⟨235, true, (474289/1000000)⟩, ⟨38, true, (68197/200000)⟩, ⟨357, false, (75431/200000)⟩, ⟨56, false, (607687/1000000)⟩, ⟨34, true, (231083/500000)⟩, ⟨25, true, (360777/1000000)⟩, ⟨25, false, (616141/1000000)⟩, ⟨157, true, (18631/200000)⟩, ⟨24, true, (217187/1000000)⟩, ⟨256, true, (205481/1000000)⟩, ⟨126, true, (20581/125000)⟩, ⟨246, true, (11643/100000)⟩, ⟨48, true, (151473/1000000)⟩, ⟨356, true, (2747/15625)⟩, ⟨358, true, (13087/100000)⟩, ⟨15, true, (143387/1000000)⟩, ⟨569, true, (20601/62500)⟩, ⟨146, true, (44171/125000)⟩, ⟨37, true, (20317/50000)⟩, ⟨35, true, (356791/500000)⟩, ⟨58, true, (100411/250000)⟩, ⟨127, true, (157779/1000000)⟩, ⟨567, true, (28433/250000)⟩, ⟨67, true, (11017/50000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 29, 30, 32, 36, 37, 38, 41, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [47, 2, 72, 24, 76, 11], ⟨27, true, (88561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [47, 61, 2, 74, 11, 64], ⟨346, true, (139761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 62, 3, 75, 28, 22, 53], ⟨568, true, (92897/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 31, 32, 75, 29, 0], ⟨578, true, (103603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [44, 62, 69, 74, 18, 14, 22], ⟨46, true, (116121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [45, 63, 70, 75, 16, 30, 31], ⟨56, true, (1781/4000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [46, 64, 71, 76, 5, 30, 11], ⟨67, true, (227423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [47, 65, 72, 77, 74, 9, 3], ⟨567, true, (1778/15625)⟩⟩]
def state36 : List Endpoint := [⟨567, true, (1778/15625)⟩, ⟨67, true, (227423/1000000)⟩, ⟨56, true, (1781/4000)⟩, ⟨46, true, (116121/500000)⟩, ⟨578, true, (103603/1000000)⟩, ⟨568, true, (92897/500000)⟩, ⟨346, true, (139761/1000000)⟩, ⟨27, true, (88561/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [47, 21, 35, 75, 25, 40, 31], ⟨467, true, (74327/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 12, 0, 63, 64, 59, 31], ⟨579, true, (24583/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [10, 59, 62, 1, 78, 26, 76], ⟨127, true, (158063/1000000)⟩⟩, ⟨.polynomial 42, [36, 56], ⟨58, true, (401729/1000000)⟩⟩, ⟨.polynomial 46, [11, 84, 79], ⟨25, true, (181561/500000)⟩⟩, ⟨.polynomial 47, [86, 8, 11], ⟨34, true, (465003/1000000)⟩⟩, ⟨.polynomial 59, [87, 8, 33], ⟨35, true, (357029/500000)⟩⟩, ⟨.polynomial 1, [88, 16, 75], ⟨13, true, (201163/500000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (201163/500000)⟩, ⟨35, true, (357029/500000)⟩, ⟨34, true, (465003/1000000)⟩, ⟨25, true, (181561/500000)⟩, ⟨58, true, (401729/1000000)⟩, ⟨127, true, (158063/1000000)⟩, ⟨579, true, (24583/200000)⟩, ⟨467, true, (74327/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [89, 9, 75], ⟨37, true, (413423/1000000)⟩⟩, ⟨.polynomial 70, [87, 34, 15], ⟨234, true, (349191/1000000)⟩⟩, ⟨.polynomial 68, [72, 9, 21], ⟨146, true, (359903/1000000)⟩⟩, ⟨.polynomial 51, [11, 9, 68], ⟨569, true, (329707/1000000)⟩⟩, ⟨.polynomial 52, [96, 92, 7, 3, 67], ⟨27, true, (22643/125000)⟩⟩, ⟨.polynomial 66, [5, 15, 94, 42, 68], ⟨16, true, (219591/1000000)⟩⟩, ⟨.polynomial 53, [7, 93, 6, 26, 66], ⟨15, true, (144521/1000000)⟩⟩, ⟨.polynomial 4, [8, 85, 30, 87, 71], ⟨358, true, (131107/1000000)⟩⟩]
def state38 : List Endpoint := [⟨358, true, (131107/1000000)⟩, ⟨15, true, (144521/1000000)⟩, ⟨16, true, (219591/1000000)⟩, ⟨27, true, (22643/125000)⟩, ⟨569, true, (329707/1000000)⟩, ⟨146, true, (359903/1000000)⟩, ⟨234, true, (349191/1000000)⟩, ⟨37, true, (413423/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 5, [10, 84, 97, 87, 70], ⟨346, true, (438/3125)⟩⟩, ⟨.polynomial 6, [10, 85, 98, 86, 71], ⟨356, true, (43969/250000)⟩⟩, ⟨.polynomial 71, [11, 93, 98, 32, 38], ⟨357, true, (22421/125000)⟩⟩, ⟨.polynomial 10, [11, 77, 98, 88, 69], ⟨139, true, (131949/1000000)⟩⟩, ⟨.polynomial 54, [35, 84, 16, 90, 65], ⟨48, true, (151741/1000000)⟩⟩, ⟨.polynomial 63, [15, 94, 91, 103, 0, 99, 74], ⟨246, true, (117037/1000000)⟩⟩, ⟨.polynomial 55, [91, 104, 7, 100, 14, 45, 77], ⟨126, true, (166321/1000000)⟩⟩, ⟨.polynomial 16, [16, 96, 7, 105, 19, 101, 76], ⟨256, true, (205613/1000000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (205613/1000000)⟩, ⟨126, true, (166321/1000000)⟩, ⟨246, true, (117037/1000000)⟩, ⟨48, true, (151741/1000000)⟩, ⟨139, true, (131949/1000000)⟩, ⟨357, true, (22421/125000)⟩, ⟨356, true, (43969/250000)⟩, ⟨346, true, (438/3125)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨256, true, (205613/1000000)⟩, ⟨126, true, (166321/1000000)⟩, ⟨246, true, (117037/1000000)⟩, ⟨48, true, (151741/1000000)⟩, ⟨139, true, (131949/1000000)⟩, ⟨357, true, (22421/125000)⟩, ⟨356, true, (43969/250000)⟩, ⟨346, true, (438/3125)⟩, ⟨358, true, (131107/1000000)⟩, ⟨15, true, (144521/1000000)⟩, ⟨16, true, (219591/1000000)⟩, ⟨27, true, (22643/125000)⟩, ⟨569, true, (329707/1000000)⟩, ⟨146, true, (359903/1000000)⟩, ⟨234, true, (349191/1000000)⟩, ⟨37, true, (413423/1000000)⟩, ⟨13, true, (201163/500000)⟩, ⟨35, true, (357029/500000)⟩, ⟨34, true, (465003/1000000)⟩, ⟨25, true, (181561/500000)⟩, ⟨58, true, (401729/1000000)⟩, ⟨127, true, (158063/1000000)⟩, ⟨579, true, (24583/200000)⟩, ⟨567, true, (1778/15625)⟩, ⟨67, true, (227423/1000000)⟩, ⟨56, true, (1781/4000)⟩, ⟨46, true, (116121/500000)⟩, ⟨568, true, (92897/500000)⟩, ⟨357, false, (75431/200000)⟩, ⟨56, false, (607687/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 40, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 72, [76, 57, 14, 72, 18, 67, 28], ⟨24, true, (111849/500000)⟩⟩, ⟨.polynomial 73, [17, 23, 5, 73, 72, 6, 45], ⟨157, true, (94233/1000000)⟩⟩, ⟨.polynomial 24, [78, 29, 19, 67, 21, 60, 43], ⟨68, true, (155987/1000000)⟩⟩, ⟨.polynomial 57, [36, 32, 3], ⟨25, false, (153997/250000)⟩⟩, ⟨.polynomial 26, [15, 76, 71], ⟨25, true, (45893/125000)⟩⟩, ⟨.polynomial 27, [78, 31, 12], ⟨34, true, (232701/500000)⟩⟩, ⟨.polynomial 28, [79, 31, 12], ⟨35, true, (357063/500000)⟩⟩, ⟨.polynomial 28, [54, 80, 13], ⟨56, false, (607619/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, false, (607619/1000000)⟩, ⟨35, true, (357063/500000)⟩, ⟨34, true, (232701/500000)⟩, ⟨25, true, (45893/125000)⟩, ⟨25, false, (153997/250000)⟩, ⟨68, true, (155987/1000000)⟩, ⟨157, true, (94233/1000000)⟩, ⟨24, true, (111849/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [55, 23, 80], ⟨357, false, (46259/125000)⟩⟩, ⟨.polynomial 29, [82, 19, 69], ⟨13, true, (405591/1000000)⟩⟩, ⟨.polynomial 31, [83, 7, 68], ⟨38, true, (341987/1000000)⟩⟩, ⟨.polynomial 34, [81, 11, 17], ⟨235, true, (474489/1000000)⟩⟩, ⟨.polynomial 36, [27, 57], ⟨78, true, (5797/31250)⟩⟩, ⟨.polynomial 37, [25, 5], ⟨59, true, (66937/500000)⟩⟩, ⟨.polynomial 65, [38, 50], ⟨167, true, (2441/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [11, 82, 87, 26, 8, 3], ⟨357, true, (179453/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (179453/1000000)⟩, ⟨167, true, (2441/20000)⟩, ⟨59, true, (66937/500000)⟩, ⟨78, true, (5797/31250)⟩, ⟨235, true, (474489/1000000)⟩, ⟨38, true, (341987/1000000)⟩, ⟨13, true, (405591/1000000)⟩, ⟨357, false, (46259/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [63, 22, 41, 89, 6, 25], ⟨16, true, (22137/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [64, 23, 42, 90, 60, 55, 72], ⟨469, false, (726549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [65, 2, 90, 33, 94, 13], ⟨27, true, (183041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [65, 79, 2, 92, 13, 82], ⟨346, true, (140217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [66, 80, 3, 93, 13, 81], ⟨356, true, (35177/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 81, 4, 94, 41, 29, 72], ⟨568, true, (23247/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [14, 45, 46, 94, 42, 0], ⟨578, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [63, 81, 88, 93, 22, 17, 26], ⟨46, true, (117243/500000)⟩⟩]
def state42 : List Endpoint := [⟨46, true, (117243/500000)⟩, ⟨578, true, (51849/500000)⟩, ⟨568, true, (23247/125000)⟩, ⟨356, true, (35177/200000)⟩, ⟨346, true, (140217/1000000)⟩, ⟨27, true, (183041/1000000)⟩, ⟨469, false, (726549/1000000)⟩, ⟨16, true, (22137/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [64, 82, 89, 94, 19, 17, 44], ⟨56, true, (22451/50000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [65, 83, 90, 95, 6, 40, 12], ⟨67, true, (58251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [66, 84, 91, 96, 93, 10, 3], ⟨567, true, (56923/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 25, 48, 94, 29, 59, 40], ⟨467, true, (74911/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 13, 0, 82, 83, 78, 40], ⟨579, true, (61463/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [11, 78, 81, 1, 97, 30, 95], ⟨127, true, (3957/25000)⟩⟩, ⟨.polynomial 42, [23, 75], ⟨58, true, (100509/250000)⟩⟩, ⟨.polynomial 46, [12, 103, 98], ⟨25, true, (369041/1000000)⟩⟩]
def state43 : List Endpoint := [⟨25, true, (369041/1000000)⟩, ⟨58, true, (100509/250000)⟩, ⟨127, true, (3957/25000)⟩, ⟨579, true, (61463/500000)⟩, ⟨467, true, (74911/500000)⟩, ⟨567, true, (56923/500000)⟩, ⟨67, true, (58251/250000)⟩, ⟨56, true, (22451/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨25, true, (369041/1000000)⟩, ⟨58, true, (100509/250000)⟩, ⟨127, true, (3957/25000)⟩, ⟨579, true, (61463/500000)⟩, ⟨467, true, (74911/500000)⟩, ⟨567, true, (56923/500000)⟩, ⟨67, true, (58251/250000)⟩, ⟨56, true, (22451/50000)⟩, ⟨46, true, (117243/500000)⟩, ⟨568, true, (23247/125000)⟩, ⟨356, true, (35177/200000)⟩, ⟨346, true, (140217/1000000)⟩, ⟨16, true, (22137/100000)⟩, ⟨167, true, (2441/20000)⟩, ⟨59, true, (66937/500000)⟩, ⟨38, true, (341987/1000000)⟩, ⟨357, false, (46259/125000)⟩, ⟨25, false, (153997/250000)⟩, ⟨256, true, (205613/1000000)⟩, ⟨246, true, (117037/1000000)⟩, ⟨15, true, (144521/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨349, false, (2071288247/2520040000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52059629949/63001000000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 17, 18, 21, 23, 28, 32, 34, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 47, [64, 8, 11], ⟨34, true, (467703/1000000)⟩⟩, ⟨.polynomial 59, [65, 8, 11], ⟨35, true, (143581/200000)⟩⟩, ⟨.polynomial 59, [40, 66, 12], ⟨56, false, (60761/100000)⟩⟩, ⟨.polynomial 1, [67, 15, 54], ⟨13, true, (40737/100000)⟩⟩, ⟨.polynomial 48, [68, 10, 54], ⟨37, true, (104751/250000)⟩⟩, ⟨.polynomial 70, [66, 24, 16], ⟨234, true, (175127/500000)⟩⟩, ⟨.polynomial 74, [67, 24, 16], ⟨235, true, (237249/500000)⟩⟩, ⟨.polynomial 68, [52, 11, 20], ⟨146, true, (45609/125000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (45609/125000)⟩, ⟨235, true, (237249/500000)⟩, ⟨234, true, (175127/500000)⟩, ⟨37, true, (104751/250000)⟩, ⟨13, true, (40737/100000)⟩, ⟨56, false, (60761/100000)⟩, ⟨35, true, (143581/200000)⟩, ⟨34, true, (467703/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [13, 11, 48], ⟨569, true, (82443/250000)⟩⟩, ⟨.polynomial 52, [76, 72, 9, 4, 47], ⟨27, true, (93143/500000)⟩⟩, ⟨.polynomial 66, [6, 17, 74, 30, 48], ⟨16, true, (112013/500000)⟩⟩, ⟨.polynomial 53, [9, 73, 7, 25, 46], ⟨15, true, (145791/1000000)⟩⟩, ⟨.polynomial 4, [10, 65, 27, 67, 51], ⟨358, true, (131689/1000000)⟩⟩, ⟨.polynomial 5, [12, 64, 77, 67, 50], ⟨346, true, (140541/1000000)⟩⟩, ⟨.polynomial 6, [12, 65, 78, 66, 51], ⟨356, true, (88209/500000)⟩⟩, ⟨.polynomial 71, [13, 73, 78, 8, 32], ⟨357, true, (7201/40000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (7201/40000)⟩, ⟨356, true, (88209/500000)⟩, ⟨346, true, (140541/1000000)⟩, ⟨358, true, (131689/1000000)⟩, ⟨15, true, (145791/1000000)⟩, ⟨16, true, (112013/500000)⟩, ⟨27, true, (93143/500000)⟩, ⟨569, true, (82443/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [12, 57, 78, 68, 49], ⟨139, true, (6633/50000)⟩⟩, ⟨.polynomial 54, [32, 64, 18, 70, 45], ⟨48, true, (152009/1000000)⟩⟩, ⟨.polynomial 63, [17, 74, 71, 83, 0, 79, 54], ⟨246, true, (58763/500000)⟩⟩, ⟨.polynomial 55, [71, 84, 7, 80, 15, 37, 57], ⟨126, true, (1677/10000)⟩⟩, ⟨.polynomial 16, [18, 76, 7, 85, 21, 81, 56], ⟨256, true, (103197/500000)⟩⟩, ⟨.polynomial 72, [88, 69, 15, 84, 20, 79, 37], ⟨24, true, (9157/40000)⟩⟩, ⟨.polynomial 73, [18, 25, 5, 85, 84, 6, 57], ⟨157, true, (95137/1000000)⟩⟩, ⟨.polynomial 24, [90, 32, 21, 79, 23, 72, 55], ⟨68, true, (31443/200000)⟩⟩]
def state46 : List Endpoint := [⟨68, true, (31443/200000)⟩, ⟨157, true, (95137/1000000)⟩, ⟨24, true, (9157/40000)⟩, ⟨256, true, (103197/500000)⟩, ⟨126, true, (1677/10000)⟩, ⟨246, true, (58763/500000)⟩, ⟨48, true, (152009/1000000)⟩, ⟨139, true, (6633/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [48, 21, 3], ⟨25, false, (61513/100000)⟩⟩, ⟨.polynomial 26, [15, 88, 83], ⟨25, true, (186143/500000)⟩⟩, ⟨.polynomial 27, [90, 34, 12], ⟨34, true, (468027/1000000)⟩⟩, ⟨.polynomial 28, [91, 34, 12], ⟨35, true, (359219/500000)⟩⟩, ⟨.polynomial 28, [66, 92, 13], ⟨56, false, (607077/1000000)⟩⟩, ⟨.polynomial 69, [67, 24, 92], ⟨357, false, (364491/1000000)⟩⟩, ⟨.polynomial 29, [94, 19, 81], ⟨13, true, (205013/500000)⟩⟩, ⟨.polynomial 31, [95, 7, 80], ⟨38, true, (68643/200000)⟩⟩]
def state47 : List Endpoint := [⟨38, true, (68643/200000)⟩, ⟨13, true, (205013/500000)⟩, ⟨357, false, (364491/1000000)⟩, ⟨56, false, (607077/1000000)⟩, ⟨35, true, (359219/500000)⟩, ⟨34, true, (468027/1000000)⟩, ⟨25, true, (186143/500000)⟩, ⟨25, false, (61513/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [93, 11, 17], ⟨235, true, (118953/250000)⟩⟩, ⟨.polynomial 36, [28, 69], ⟨78, true, (23501/125000)⟩⟩, ⟨.polynomial 37, [25, 5], ⟨59, true, (33519/250000)⟩⟩, ⟨.polynomial 65, [41, 62], ⟨167, true, (25009/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [11, 94, 99, 26, 8, 3], ⟨357, true, (36111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [75, 22, 44, 101, 6, 25], ⟨16, true, (225521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,9, true⟩, [76, 23, 45, 102, 72, 67, 84], ⟨469, false, (72653/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [77, 2, 102, 34, 106, 13], ⟨27, true, (187837/1000000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (187837/1000000)⟩, ⟨469, false, (72653/100000)⟩, ⟨16, true, (225521/1000000)⟩, ⟨357, true, (36111/200000)⟩, ⟨167, true, (25009/200000)⟩, ⟨59, true, (33519/250000)⟩, ⟨78, true, (23501/125000)⟩, ⟨235, true, (118953/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨27, true, (187837/1000000)⟩, ⟨469, false, (72653/100000)⟩, ⟨16, true, (225521/1000000)⟩, ⟨357, true, (36111/200000)⟩, ⟨167, true, (25009/200000)⟩, ⟨59, true, (33519/250000)⟩, ⟨78, true, (23501/125000)⟩, ⟨38, true, (68643/200000)⟩, ⟨357, false, (364491/1000000)⟩, ⟨56, false, (607077/1000000)⟩, ⟨35, true, (359219/500000)⟩, ⟨34, true, (468027/1000000)⟩, ⟨25, true, (186143/500000)⟩, ⟨25, false, (61513/100000)⟩, ⟨157, true, (95137/1000000)⟩, ⟨24, true, (9157/40000)⟩, ⟨256, true, (103197/500000)⟩, ⟨126, true, (1677/10000)⟩, ⟨246, true, (58763/500000)⟩, ⟨48, true, (152009/1000000)⟩, ⟨139, true, (6633/50000)⟩, ⟨358, true, (131689/1000000)⟩, ⟨15, true, (145791/1000000)⟩, ⟨569, true, (82443/250000)⟩, ⟨146, true, (45609/125000)⟩, ⟨37, true, (104751/250000)⟩, ⟨58, true, (100509/250000)⟩, ⟨127, true, (3957/25000)⟩, ⟨567, true, (56923/500000)⟩, ⟨67, true, (58251/250000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (529671/1000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 27, 28, 31, 32, 35, 41, 42, 45, 46, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [45, 3, 70, 25, 69, 20, 48], ⟨179, true, (12151/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [45, 59, 3, 72, 12, 62], ⟨346, true, (70293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [46, 60, 4, 73, 12, 61], ⟨356, true, (176493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [47, 61, 5, 74, 29, 24, 52], ⟨568, true, (186437/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 32, 33, 74, 30, 0], ⟨578, true, (20791/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [44, 61, 68, 73, 20, 16, 24], ⟨46, true, (59081/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [45, 62, 69, 74, 18, 16, 32], ⟨56, true, (226473/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [46, 63, 70, 75, 7, 32, 13], ⟨67, true, (237477/1000000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (237477/1000000)⟩, ⟨56, true, (226473/500000)⟩, ⟨46, true, (59081/250000)⟩, ⟨578, true, (20791/200000)⟩, ⟨568, true, (186437/1000000)⟩, ⟨356, true, (176493/1000000)⟩, ⟨346, true, (70293/500000)⟩, ⟨179, true, (12151/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [47, 64, 71, 76, 73, 11, 3], ⟨567, true, (57069/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [47, 23, 36, 74, 27, 41, 33], ⟨467, true, (15073/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 14, 0, 62, 63, 58, 33], ⟨579, true, (24587/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [12, 58, 61, 1, 77, 28, 75], ⟨127, true, (79229/500000)⟩⟩, ⟨.polynomial 42, [22, 55], ⟨58, true, (404463/1000000)⟩⟩, ⟨.polynomial 46, [13, 83, 78], ⟨25, true, (373837/1000000)⟩⟩, ⟨.polynomial 47, [85, 8, 12], ⟨34, true, (46991/100000)⟩⟩, ⟨.polynomial 59, [86, 8, 12], ⟨35, true, (722439/1000000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (722439/1000000)⟩, ⟨34, true, (46991/100000)⟩, ⟨25, true, (373837/1000000)⟩, ⟨58, true, (404463/1000000)⟩, ⟨127, true, (79229/500000)⟩, ⟨579, true, (24587/200000)⟩, ⟨467, true, (15073/100000)⟩, ⟨567, true, (57069/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [61, 87, 13], ⟨56, false, (303501/500000)⟩⟩, ⟨.polynomial 1, [88, 19, 75], ⟨13, true, (411521/1000000)⟩⟩, ⟨.polynomial 48, [89, 10, 75], ⟨37, true, (423477/1000000)⟩⟩, ⟨.polynomial 70, [87, 37, 17], ⟨234, true, (43889/125000)⟩⟩, ⟨.polynomial 74, [88, 36, 17], ⟨235, true, (475887/1000000)⟩⟩, ⟨.polynomial 68, [73, 11, 25], ⟨146, true, (14751/40000)⟩⟩, ⟨.polynomial 51, [13, 11, 69], ⟨569, true, (330073/1000000)⟩⟩, ⟨.polynomial 52, [97, 93, 9, 4, 68], ⟨27, true, (95243/500000)⟩⟩]
def state51 : List Endpoint := [⟨27, true, (95243/500000)⟩, ⟨569, true, (330073/1000000)⟩, ⟨146, true, (14751/40000)⟩, ⟨235, true, (475887/1000000)⟩, ⟨234, true, (43889/125000)⟩, ⟨37, true, (423477/1000000)⟩, ⟨13, true, (411521/1000000)⟩, ⟨56, false, (303501/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨27, true, (95243/500000)⟩, ⟨569, true, (330073/1000000)⟩, ⟨146, true, (14751/40000)⟩, ⟨235, true, (475887/1000000)⟩, ⟨234, true, (43889/125000)⟩, ⟨37, true, (423477/1000000)⟩, ⟨13, true, (411521/1000000)⟩, ⟨56, false, (303501/500000)⟩, ⟨35, true, (722439/1000000)⟩, ⟨34, true, (46991/100000)⟩, ⟨25, true, (373837/1000000)⟩, ⟨58, true, (404463/1000000)⟩, ⟨127, true, (79229/500000)⟩, ⟨579, true, (24587/200000)⟩, ⟨567, true, (57069/500000)⟩, ⟨67, true, (237477/1000000)⟩, ⟨56, true, (226473/500000)⟩, ⟨46, true, (59081/250000)⟩, ⟨568, true, (186437/1000000)⟩, ⟨179, true, (12151/125000)⟩, ⟨59, true, (33519/250000)⟩, ⟨38, true, (68643/200000)⟩, ⟨357, false, (364491/1000000)⟩, ⟨25, false, (61513/100000)⟩, ⟨15, true, (145791/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨16, false, (47399/100000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (529671/1000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 29, 31, 32, 37, 46, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [6, 16, 63, 24, 40], ⟨16, true, (22813/100000)⟩⟩, ⟨.polynomial 53, [9, 62, 7, 21, 38], ⟨15, true, (29413/200000)⟩⟩, ⟨.polynomial 4, [10, 56, 23, 58, 43], ⟨358, true, (66191/500000)⟩⟩, ⟨.polynomial 5, [12, 55, 66, 58, 42], ⟨346, true, (35213/250000)⟩⟩, ⟨.polynomial 6, [12, 56, 67, 57, 43], ⟨356, true, (5533/31250)⟩⟩, ⟨.polynomial 71, [13, 63, 67, 8, 28], ⟨357, true, (181171/1000000)⟩⟩, ⟨.polynomial 10, [12, 49, 67, 59, 42], ⟨139, true, (26649/200000)⟩⟩, ⟨.polynomial 54, [28, 55, 18, 61, 39], ⟨48, true, (38189/250000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (38189/250000)⟩, ⟨139, true, (26649/200000)⟩, ⟨357, true, (181171/1000000)⟩, ⟨356, true, (5533/31250)⟩, ⟨346, true, (35213/250000)⟩, ⟨358, true, (66191/500000)⟩, ⟨15, true, (29413/200000)⟩, ⟨16, true, (22813/100000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [17, 65, 62, 72, 0, 68, 46], ⟨246, true, (118013/1000000)⟩⟩, ⟨.polynomial 16, [17, 66, 6, 73, 20, 69, 47], ⟨256, true, (25957/125000)⟩⟩, ⟨.polynomial 72, [76, 59, 14, 72, 19, 68, 32], ⟨24, true, (233213/1000000)⟩⟩, ⟨.polynomial 73, [17, 24, 4, 73, 72, 5, 48], ⟨157, true, (23987/250000)⟩⟩, ⟨.polynomial 24, [78, 30, 20, 69, 22, 62, 47], ⟨68, true, (6337/40000)⟩⟩, ⟨.polynomial 64, [11, 55, 12, 26, 29, 32, 38], ⟨79, true, (118691/1000000)⟩⟩, ⟨.polynomial 75, [44, 24, 54], ⟨235, false, (375829/500000)⟩⟩, ⟨.polynomial 57, [43, 22, 5], ⟨25, false, (30663/50000)⟩⟩]
def state53 : List Endpoint := [⟨25, false, (30663/50000)⟩, ⟨235, false, (375829/500000)⟩, ⟨79, true, (118691/1000000)⟩, ⟨68, true, (6337/40000)⟩, ⟨157, true, (23987/250000)⟩, ⟨24, true, (233213/1000000)⟩, ⟨256, true, (25957/125000)⟩, ⟨246, true, (118013/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 26, [16, 78, 74], ⟨25, true, (188243/500000)⟩⟩, ⟨.polynomial 27, [80, 34, 13], ⟨34, true, (14693/31250)⟩⟩, ⟨.polynomial 28, [81, 34, 13], ⟨35, true, (361501/500000)⟩⟩, ⟨.polynomial 28, [59, 82, 14], ⟨56, false, (606439/1000000)⟩⟩, ⟨.polynomial 29, [83, 19, 72], ⟨13, true, (41413/100000)⟩⟩, ⟨.polynomial 31, [84, 8, 71], ⟨38, true, (13777/40000)⟩⟩, ⟨.polynomial 34, [82, 12, 17], ⟨235, true, (29857/62500)⟩⟩, ⟨.polynomial 36, [28, 61], ⟨78, true, (38003/200000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (38003/200000)⟩, ⟨235, true, (29857/62500)⟩, ⟨38, true, (13777/40000)⟩, ⟨13, true, (41413/100000)⟩, ⟨56, false, (606439/1000000)⟩, ⟨35, true, (361501/500000)⟩, ⟨34, true, (14693/31250)⟩, ⟨25, true, (188243/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 37, [25, 4], ⟨59, true, (33601/250000)⟩⟩, ⟨.polynomial 65, [40, 56], ⟨167, true, (25489/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [10, 84, 88, 26, 7, 3], ⟨357, true, (91043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [11, 85, 89, 27, 5, 86, 24], ⟨378, true, (46693/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [68, 23, 44, 91, 7, 26], ⟨16, true, (114807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [69, 2, 91, 34, 95, 12], ⟨27, true, (95883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 82, 1, 93, 12, 85], ⟨346, true, (140889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [70, 83, 2, 94, 12, 84], ⟨356, true, (11071/62500)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (11071/62500)⟩, ⟨346, true, (140889/1000000)⟩, ⟨27, true, (95883/500000)⟩, ⟨16, true, (114807/500000)⟩, ⟨378, true, (46693/250000)⟩, ⟨357, true, (91043/500000)⟩, ⟨167, true, (25489/200000)⟩, ⟨59, true, (33601/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨356, true, (11071/62500)⟩, ⟨346, true, (140889/1000000)⟩, ⟨27, true, (95883/500000)⟩, ⟨16, true, (114807/500000)⟩, ⟨378, true, (46693/250000)⟩, ⟨357, true, (91043/500000)⟩, ⟨167, true, (25489/200000)⟩, ⟨59, true, (33601/250000)⟩, ⟨78, true, (38003/200000)⟩, ⟨38, true, (13777/40000)⟩, ⟨56, false, (606439/1000000)⟩, ⟨35, true, (361501/500000)⟩, ⟨34, true, (14693/31250)⟩, ⟨25, true, (188243/500000)⟩, ⟨235, false, (375829/500000)⟩, ⟨79, true, (118691/1000000)⟩, ⟨157, true, (23987/250000)⟩, ⟨24, true, (233213/1000000)⟩, ⟨246, true, (118013/1000000)⟩, ⟨48, true, (38189/250000)⟩, ⟨358, true, (66191/500000)⟩, ⟨15, true, (29413/200000)⟩, ⟨569, true, (330073/1000000)⟩, ⟨146, true, (14751/40000)⟩, ⟨37, true, (423477/1000000)⟩, ⟨58, true, (404463/1000000)⟩, ⟨127, true, (79229/500000)⟩, ⟨567, true, (57069/500000)⟩, ⟨67, true, (237477/1000000)⟩, ⟨146, false, (735583/1000000)⟩, ⟨456, true, (18177/125000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨358, false, (12517911839/27500000000)⟩, ⟨125, false, (26010864349/31500500000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨39, false, (26209061981/31500500000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52147493001/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26810539/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 29, 30, 33, 34, 37, 43, 44, 46, 47, 58, 59, 60, 61, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [38, 50, 3, 60, 25, 20, 43], ⟨568, true, (187277/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [11, 28, 29, 60, 26, 0], ⟨578, true, (104843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [37, 50, 56, 59, 19, 14, 21], ⟨46, true, (59533/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [38, 51, 57, 60, 16, 14, 28], ⟨56, true, (114211/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [39, 52, 58, 61, 6, 28, 12], ⟨67, true, (120243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [40, 53, 59, 62, 60, 10, 3], ⟨567, true, (114657/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 22, 32, 61, 24, 36, 29], ⟨467, true, (75757/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 13, 0, 52, 53, 49, 29], ⟨579, true, (122973/1000000)⟩⟩]
def state56 : List Endpoint := [⟨579, true, (122973/1000000)⟩, ⟨467, true, (75757/500000)⟩, ⟨567, true, (114657/1000000)⟩, ⟨67, true, (120243/500000)⟩, ⟨56, true, (114211/250000)⟩, ⟨46, true, (59533/250000)⟩, ⟨578, true, (104843/1000000)⟩, ⟨568, true, (187277/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 42, [19, 45], ⟨58, true, (407033/1000000)⟩⟩, ⟨.polynomial 46, [11, 68, 64], ⟨25, true, (188883/500000)⟩⟩, ⟨.polynomial 47, [70, 7, 11], ⟨34, true, (472021/1000000)⟩⟩, ⟨.polynomial 59, [71, 7, 11], ⟨35, true, (36349/50000)⟩⟩, ⟨.polynomial 59, [51, 72, 12], ⟨56, false, (606359/1000000)⟩⟩, ⟨.polynomial 1, [73, 16, 63], ⟨13, true, (207807/500000)⟩⟩, ⟨.polynomial 48, [74, 9, 63], ⟨37, true, (213243/500000)⟩⟩, ⟨.polynomial 51, [9, 7, 56], ⟨569, true, (33063/100000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (33063/100000)⟩, ⟨37, true, (213243/500000)⟩, ⟨13, true, (207807/500000)⟩, ⟨56, false, (606359/1000000)⟩, ⟨35, true, (36349/50000)⟩, ⟨34, true, (472021/1000000)⟩, ⟨25, true, (188883/500000)⟩, ⟨58, true, (407033/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 52, [79, 75, 6, 1, 55], ⟨27, true, (193681/1000000)⟩⟩, ⟨.polynomial 66, [3, 13, 77, 38, 56], ⟨16, true, (232229/1000000)⟩⟩, ⟨.polynomial 53, [6, 76, 4, 25, 54], ⟨15, true, (37099/250000)⟩⟩, ⟨.polynomial 4, [7, 71, 28, 72, 59], ⟨358, true, (8317/62500)⟩⟩, ⟨.polynomial 6, [8, 70, 80, 71, 58], ⟨356, true, (5553/31250)⟩⟩, ⟨.polynomial 54, [30, 68, 12, 73, 54], ⟨48, true, (19191/125000)⟩⟩, ⟨.polynomial 63, [11, 76, 74, 83, 0, 79, 59], ⟨246, true, (14811/125000)⟩⟩, ⟨.polynomial 16, [11, 77, 3, 84, 14, 80, 60], ⟨256, true, (104471/500000)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (104471/500000)⟩, ⟨246, true, (14811/125000)⟩, ⟨48, true, (19191/125000)⟩, ⟨356, true, (5553/31250)⟩, ⟨358, true, (8317/62500)⟩, ⟨15, true, (37099/250000)⟩, ⟨16, true, (232229/1000000)⟩, ⟨27, true, (193681/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨256, true, (104471/500000)⟩, ⟨246, true, (14811/125000)⟩, ⟨356, true, (5553/31250)⟩, ⟨358, true, (8317/62500)⟩, ⟨15, true, (37099/250000)⟩, ⟨16, true, (232229/1000000)⟩, ⟨27, true, (193681/1000000)⟩, ⟨569, true, (33063/100000)⟩, ⟨37, true, (213243/500000)⟩, ⟨56, false, (606359/1000000)⟩, ⟨35, true, (36349/50000)⟩, ⟨25, true, (188883/500000)⟩, ⟨58, true, (407033/1000000)⟩, ⟨579, true, (122973/1000000)⟩, ⟨567, true, (114657/1000000)⟩, ⟨67, true, (120243/500000)⟩, ⟨56, true, (114211/250000)⟩, ⟨568, true, (187277/1000000)⟩, ⟨378, true, (46693/250000)⟩, ⟨78, true, (38003/200000)⟩, ⟨235, false, (375829/500000)⟩, ⟨79, true, (118691/1000000)⟩, ⟨26, false, (106957/500000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨38, false, (141558251/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3449520288403/13805000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 23, 28, 32, 38, 39, 55, 56, 59, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 76, [8, 38, 18, 45, 19, 41, 25], ⟨267, true, (132459/1000000)⟩⟩, ⟨.polynomial 24, [48, 18, 11, 39, 12, 35, 21], ⟨68, true, (159857/1000000)⟩⟩, ⟨.polynomial 67, [13, 30, 2, 23, 47, 15, 11], ⟨279, true, (117699/1000000)⟩⟩, ⟨.polynomial 57, [25, 12, 3], ⟨25, false, (611331/1000000)⟩⟩, ⟨.polynomial 26, [10, 47, 43], ⟨25, true, (379681/1000000)⟩⟩, ⟨.polynomial 28, [49, 21, 7], ⟨35, true, (36377/50000)⟩⟩, ⟨.polynomial 28, [33, 50, 8], ⟨56, false, (605799/1000000)⟩⟩, ⟨.polynomial 29, [51, 12, 43], ⟨13, true, (418229/1000000)⟩⟩]
def state59 : List Endpoint := [⟨13, true, (418229/1000000)⟩, ⟨56, false, (605799/1000000)⟩, ⟨35, true, (36377/50000)⟩, ⟨25, true, (379681/1000000)⟩, ⟨25, false, (611331/1000000)⟩, ⟨279, true, (117699/1000000)⟩, ⟨68, true, (159857/1000000)⟩, ⟨267, true, (132459/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 31, [52, 6, 42], ⟨38, true, (345857/1000000)⟩⟩, ⟨.polynomial 34, [50, 9, 11], ⟨235, true, (239819/500000)⟩⟩, ⟨.polynomial 77, [51, 9, 45], ⟨237, true, (318459/1000000)⟩⟩, ⟨.polynomial 78, [50, 8, 24], ⟨259, true, (41709/125000)⟩⟩, ⟨.polynomial 36, [20, 37], ⟨78, true, (38273/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [9, 52, 56, 19, 7, 3], ⟨357, true, (45911/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [41, 16, 30, 58, 6, 18], ⟨16, true, (233733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [42, 1, 58, 23, 62, 10], ⟨27, true, (194613/1000000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (194613/1000000)⟩, ⟨16, true, (233733/1000000)⟩, ⟨357, true, (45911/250000)⟩, ⟨78, true, (38273/200000)⟩, ⟨259, true, (41709/125000)⟩, ⟨237, true, (318459/1000000)⟩, ⟨235, true, (239819/500000)⟩, ⟨38, true, (345857/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [42, 52, 1, 60, 28, 19, 46], ⟨568, true, (37627/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [10, 31, 32, 60, 29, 0], ⟨578, true, (105919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [42, 52, 56, 59, 13, 12, 30], ⟨56, true, (460193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [43, 53, 57, 60, 3, 27, 6], ⟨67, true, (121257/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [44, 54, 58, 61, 59, 6, 2], ⟨567, true, (57611/500000)⟩⟩]
def state61 : List Endpoint := [⟨567, true, (57611/500000)⟩, ⟨67, true, (121257/500000)⟩, ⟨56, true, (460193/1000000)⟩, ⟨578, true, (105919/1000000)⟩, ⟨568, true, (37627/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-345857/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-36377/50000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-418229/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-33063/100000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-318459/1000000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-45911/250000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-117699/1000000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-121257/500000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-57611/500000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-460193/1000000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-14811/125000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-213243/500000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[13]), ((-211/250),[])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor34 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), (2,[6, 9]), (-1,[2, 9]), (-2,[7, 8]), (1,[2, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8]), ((-10137/20000),[])]
namespace CoordinateRelation36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor37 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-379681/1000000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-41709/125000),[])]
def factor42 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (345857/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((345857/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (36377/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((36377/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (418229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((418229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (33063/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((33063/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (318459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((318459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (45911/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((45911/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (117699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((117699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (121257/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((121257/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (57611/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((57611/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (460193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((460193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (14811/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((14811/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (213243/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((213243/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (249/1000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((249/1000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := (p.lower_separation p.lowerP).1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation35.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation36.terms (by simpa [CoordinateRelation36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (379681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((379681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨259, true, (41709/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((41709/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((56737/250000),(161357/500000)), ((73631/500000),(261973/1000000)), ((4333/6250),(721031/1000000)), ((150093/200000),(780627/1000000)), ((342321/500000),(72883/100000)), ((190677/250000),(105011/125000)), ((481071/1000000),(284209/500000)), ((81043/500000),(28399/125000)), ((141993/500000),(320553/500000)), ((549023/1000000),(390811/500000)), ((247037/250000),1), ((447257/1000000),(477419/1000000)), ((73631/500000),(334243/1000000)), ((187651/200000),1)]

def box0 : Box := [((31/251),(399333/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((529671/1000000),(220/251)), ((529671/1000000),(220/251)), ((600667/1000000),(220/251)), ((88279/250000),(161721/250000)), ((31/251),(208637/500000)), ((27447/125000),(694503/1000000)), ((386691/1000000),(156699/200000)), ((732679/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(258201/500000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(60367/250000)⟩, ⟨1,2,true,(147287/250000)⟩, ⟨2,0,false,(399333/1000000)⟩, ⟨2,5,true,(600667/1000000)⟩, ⟨3,1,false,(48971/125000)⟩, ⟨3,2,true,(76029/125000)⟩, ⟨3,11,true,(370523/1000000)⟩, ⟨4,2,false,(204049/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(399333/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((600667/1000000),(871191/1000000)), ((88279/250000),(291831/500000)), ((134259/1000000),(208637/500000)), ((27447/125000),(694503/1000000)), ((386691/1000000),(156699/200000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(115899/250000)), ((768993/1000000),1)]
def cutGroup1 : List Cut := [⟨4,3,true,(151977/250000)⟩, ⟨4,10,true,(879949/1000000)⟩, ⟨5,4,false,(1691/2000)⟩, ⟨6,5,false,(871191/1000000)⟩, ⟨6,13,true,(768993/1000000)⟩, ⟨7,7,true,(134259/1000000)⟩, ⟨8,12,false,(115899/250000)⟩, ⟨9,6,false,(291831/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(399333/1000000)), ((31/251),(48971/125000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((600667/1000000),(871191/1000000)), ((88279/250000),(291831/500000)), ((134259/1000000),(380339/1000000)), ((25951/100000),(646929/1000000)), ((129283/250000),(390811/500000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(115899/250000)), ((768993/1000000),1)]
def cutGroup2 : List Cut := [⟨9,7,false,(380339/1000000)⟩, ⟨10,9,true,(229871/500000)⟩, ⟨11,8,false,(81939/125000)⟩, ⟨12,8,true,(60301/250000)⟩, ⟨13,9,true,(129283/250000)⟩, ⟨14,8,false,(646929/1000000)⟩, ⟨15,8,true,(25951/100000)⟩, ⟨16,9,false,(390811/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(399333/1000000)), ((31/251),(261973/1000000)), ((76029/125000),(204049/250000)), ((151977/250000),(220/251)), ((529671/1000000),(1691/2000)), ((600667/1000000),(871191/1000000)), ((481071/1000000),(291831/500000)), ((14913/100000),(134849/500000)), ((25951/100000),(320553/500000)), ((129283/250000),(390811/500000)), ((879949/1000000),1), ((370523/1000000),(31657/55000)), ((31/251),(115899/250000)), ((768993/1000000),1)]
def cutGroup3 : List Cut := [⟨17,6,true,(393017/1000000)⟩, ⟨17,7,false,(134849/500000)⟩, ⟨18,7,true,(14913/100000)⟩, ⟨19,1,false,(335401/1000000)⟩, ⟨19,6,true,(20391/50000)⟩, ⟨20,8,false,(320553/500000)⟩, ⟨21,1,false,(261973/1000000)⟩, ⟨21,6,true,(481071/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134259/1000000),(399333/1000000)), ((31/251),(261973/1000000)), ((76029/125000),(204049/250000)), ((151977/250000),(871191/1000000)), ((529671/1000000),(204049/250000)), ((151977/250000),(871191/1000000)), ((481071/1000000),(291831/500000)), ((14913/100000),(28399/125000)), ((25951/100000),(320553/500000)), ((549023/1000000),(390811/500000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((31/251),(115899/250000)), ((211/250),1)]
def cutGroup4 : List Cut := [⟨21,7,false,(28399/125000)⟩, ⟨21,11,true,(447257/1000000)⟩, ⟨22,9,true,(549023/1000000)⟩, ⟨23,3,false,(871191/1000000)⟩, ⟨23,5,true,(151977/250000)⟩, ⟨24,4,false,(204049/250000)⟩, ⟨25,13,true,(211/250)⟩, ⟨26,0,true,(134259/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134259/1000000),(399333/1000000)), ((64207/500000),(261973/1000000)), ((4333/6250),(780627/1000000)), ((342321/500000),(429237/500000)), ((529671/1000000),(780627/1000000)), ((151977/250000),(429237/500000)), ((481071/1000000),(291831/500000)), ((14913/100000),(28399/125000)), ((25951/100000),(320553/500000)), ((549023/1000000),(390811/500000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((64207/500000),(115899/250000)), ((211/250),1)]
def cutGroup5 : List Cut := [⟨27,2,false,(780627/1000000)⟩, ⟨27,3,true,(342321/500000)⟩, ⟨28,4,false,(780627/1000000)⟩, ⟨29,3,false,(429237/500000)⟩, ⟨30,5,false,(429237/500000)⟩, ⟨31,12,true,(64207/500000)⟩, ⟨32,1,true,(64207/500000)⟩, ⟨33,2,true,(4333/6250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((56737/250000),(399333/1000000)), ((73631/500000),(261973/1000000)), ((4333/6250),(780627/1000000)), ((342321/500000),(780627/1000000)), ((342321/500000),(780627/1000000)), ((342321/500000),(429237/500000)), ((481071/1000000),(284209/500000)), ((14913/100000),(28399/125000)), ((141993/500000),(320553/500000)), ((549023/1000000),(390811/500000)), ((879949/1000000),1), ((447257/1000000),(31657/55000)), ((64207/500000),(115899/250000)), ((211/250),1)]
def cutGroup6 : List Cut := [⟨33,6,false,(284209/500000)⟩, ⟨34,3,false,(780627/1000000)⟩, ⟨34,4,true,(342321/500000)⟩, ⟨35,8,true,(141993/500000)⟩, ⟨36,5,true,(342321/500000)⟩, ⟨37,0,true,(142591/1000000)⟩, ⟨38,0,true,(56737/250000)⟩, ⟨39,1,true,(73631/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((56737/250000),(161357/500000)), ((73631/500000),(261973/1000000)), ((4333/6250),(721031/1000000)), ((150093/200000),(780627/1000000)), ((342321/500000),(780627/1000000)), ((190677/250000),(429237/500000)), ((481071/1000000),(284209/500000)), ((14913/100000),(28399/125000)), ((141993/500000),(320553/500000)), ((549023/1000000),(390811/500000)), ((247037/250000),1), ((447257/1000000),(477419/1000000)), ((73631/500000),(89391/200000)), ((211/250),1)]
def cutGroup7 : List Cut := [⟨2,0,false,(161357/500000)⟩, ⟨2,5,true,(190677/250000)⟩, ⟨40,12,true,(73631/500000)⟩, ⟨41,12,false,(89391/200000)⟩, ⟨4,2,false,(721031/1000000)⟩, ⟨4,3,true,(150093/200000)⟩, ⟨4,10,true,(247037/250000)⟩, ⟨4,11,false,(477419/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨5,4,false,(72883/100000)⟩, ⟨42,13,true,(170047/200000)⟩, ⟨6,5,false,(105011/125000)⟩, ⟨6,12,false,(84227/250000)⟩, ⟨6,13,true,(187651/200000)⟩, ⟨7,7,true,(81043/500000)⟩, ⟨8,12,false,(334243/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_false p hbox hs hstate61


end Stage0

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmpmppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpp
