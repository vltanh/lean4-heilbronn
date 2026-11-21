module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmppm

/-! The scalar contradiction of the BC/SH route Rpmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpmm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((7377121/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((82631241/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((92092724946853/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((12107/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (3,5,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((205973251101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((130551073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((48033763667303/866263750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-404041542139/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb20 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨169, false, (371374867742899/690250000000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (371374867742899/690250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((371374867742899/690250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (71380169/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((71380169/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3397296138403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3397296138403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 6 0 1 7 9
def clause : Clause := [[(-1,[17, 469]), (-1,[179, 46]), (-1,[79, 146]), (1,[19, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.quad (0,3,9,1) [6, 7] false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,3,9,1) [6, 7] false (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [54, 31, 51, 35, 12], ⟨346, true, (101499/1000000)⟩⟩, ⟨.polynomial 1, [54, 32, 52, 33, 13], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 2, [38, 22, 34, 27, 3], ⟨359, true, (13497/125000)⟩⟩, ⟨.polynomial 3, [44, 23, 41, 29, 9], ⟨149, true, (94441/1000000)⟩⟩, ⟨.polynomial 4, [37, 21, 31, 0, 6], ⟨469, true, (99429/1000000)⟩⟩, ⟨.polynomial 5, [46, 48, 1, 60, 44, 51, 10], ⟨47, true, (128919/1000000)⟩⟩, ⟨.polynomial 6, [38, 49, 26, 56, 3, 52, 8], ⟨57, true, (30887/250000)⟩⟩, ⟨.polynomial 7, [59, 47, 38, 66, 58, 48, 15], ⟨16, true, (128873/1000000)⟩⟩]
def state0 : List Endpoint := [⟨16, true, (128873/1000000)⟩, ⟨57, true, (30887/250000)⟩, ⟨47, true, (128919/1000000)⟩, ⟨469, true, (99429/1000000)⟩, ⟨149, true, (94441/1000000)⟩, ⟨359, true, (13497/125000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨346, true, (101499/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 64, 56, 50, 61, 48, 22], ⟨256, true, (46529/500000)⟩⟩, ⟨.polynomial 9, [68, 40, 49, 61, 65, 44, 16], ⟨46, true, (123591/1000000)⟩⟩, ⟨.polynomial 10, [68, 41, 1, 62, 66, 42, 17], ⟨56, true, (138447/1000000)⟩⟩, ⟨.polynomial 11, [57, 6, 27, 1, 54, 35, 20], ⟨467, true, (107723/1000000)⟩⟩, ⟨.polynomial 12, [65, 28, 44, 55, 64, 31, 22], ⟨379, true, (188587/1000000)⟩⟩, ⟨.polynomial 13, [64, 3, 12], ⟨34, true, (31809/100000)⟩⟩, ⟨.polynomial 14, [65, 6, 45], ⟨13, true, (314873/1000000)⟩⟩, ⟨.polynomial 15, [9, 61, 38], ⟨14, true, (314919/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (314919/1000000)⟩, ⟨13, true, (314873/1000000)⟩, ⟨34, true, (31809/100000)⟩, ⟨379, true, (188587/1000000)⟩, ⟨467, true, (107723/1000000)⟩, ⟨56, true, (138447/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨256, true, (46529/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [9, 62, 38], ⟨15, true, (77387/250000)⟩⟩, ⟨.polynomial 17, [47, 4, 33], ⟨139, true, (374587/1000000)⟩⟩, ⟨.polynomial 18, [41, 6, 36], ⟨146, true, (293723/1000000)⟩⟩, ⟨.polynomial 19, [28], ⟨39, true, (310593/1000000)⟩⟩, ⟨.polynomial 20, [65, 20], ⟨16, true, (16533/125000)⟩⟩, ⟨.polynomial 21, [38, 30], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 22, [3, 22], ⟨469, true, (34811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [35, 54, 2, 74, 9, 58], ⟨346, true, (106459/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (106459/1000000)⟩, ⟨469, true, (34811/250000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩, ⟨39, true, (310593/1000000)⟩, ⟨146, true, (293723/1000000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨15, true, (77387/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [36, 55, 3, 75, 4, 6], ⟨369, true, (96549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [37, 56, 4, 76, 35, 28], ⟨156, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [38, 57, 5, 77, 73, 23, 46], ⟨569, true, (96001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [38, 55, 71, 78, 10, 59, 48], ⟨156, true, (303459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, true⟩, [39, 56, 72, 79, 71, 15, 43], ⟨679, true, (108801/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [38, 45, 72, 75, 15, 64, 62], ⟨347, true, (71129/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [39, 46, 73, 76, 20, 11, 7], ⟨467, true, (2554/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [40, 47, 74, 77, 20, 3, 4], ⟨567, true, (1197/8000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (1197/8000)⟩, ⟨467, true, (2554/15625)⟩, ⟨347, true, (71129/250000)⟩, ⟨679, true, (108801/1000000)⟩, ⟨156, true, (303459/1000000)⟩, ⟨569, true, (96001/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨369, true, (96549/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨567, true, (1197/8000)⟩, ⟨467, true, (2554/15625)⟩, ⟨347, true, (71129/250000)⟩, ⟨679, true, (108801/1000000)⟩, ⟨156, false, (722479/1000000)⟩, ⟨369, true, (96549/1000000)⟩, ⟨346, true, (106459/1000000)⟩, ⟨69, true, (80399/500000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨14, true, (314919/1000000)⟩, ⟨13, true, (314873/1000000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨47, true, (128919/1000000)⟩, ⟨359, true, (13497/125000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 6, 7, 8, 10, 14, 16, 17, 22, 26, 29, 30, 32, 34, 35, 36, 39, 40, 41, 42, 44, 45, 46, 48, 50, 52, 54, 55, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [20, 6, 41, 43, 56, 52, 48], ⟨56, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [21, 7, 42, 44, 56, 11, 10], ⟨16, true, (31107/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [22, 8, 43, 45, 55, 52, 14], ⟨67, true, (12427/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [21, 33, 37, 5, 16, 34, 31], ⟨579, true, (94589/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 31, 4, 33, 60, 59, 58], ⟨27, true, (12923/125000)⟩⟩, ⟨.polynomial 23, [56, 16, 11], ⟨34, true, (6461/20000)⟩⟩, ⟨.polynomial 24, [57, 4, 41], ⟨13, true, (68307/200000)⟩⟩, ⟨.polynomial 25, [58, 4, 40], ⟨37, true, (31027/100000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (31027/100000)⟩, ⟨13, true, (68307/200000)⟩, ⟨34, true, (6461/20000)⟩, ⟨27, true, (12923/125000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨67, true, (12427/100000)⟩, ⟨16, true, (31107/200000)⟩, ⟨56, true, (111917/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [59, 15, 13], ⟨39, true, (350347/1000000)⟩⟩, ⟨.polynomial 27, [11, 43, 39], ⟨134, true, (117629/250000)⟩⟩, ⟨.polynomial 28, [40, 11, 37], ⟨146, true, (21841/62500)⟩⟩, ⟨.polynomial 29, [38, 37, 14], ⟨169, true, (294801/1000000)⟩⟩, ⟨.polynomial 0, [6, 47, 63, 2, 35], ⟨346, true, (55911/500000)⟩⟩, ⟨.polynomial 30, [64, 21, 4, 48, 36], ⟨369, true, (102151/1000000)⟩⟩, ⟨.polynomial 31, [4, 42, 22, 46, 31], ⟨149, true, (51353/500000)⟩⟩, ⟨.polynomial 32, [5, 59, 0, 7, 52, 62, 31], ⟨47, true, (277/2000)⟩⟩]
def state5 : List Endpoint := [⟨47, true, (277/2000)⟩, ⟨149, true, (51353/500000)⟩, ⟨369, true, (102151/1000000)⟩, ⟨346, true, (55911/500000)⟩, ⟨169, true, (294801/1000000)⟩, ⟨146, true, (21841/62500)⟩, ⟨134, true, (117629/250000)⟩, ⟨39, true, (350347/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 9, [73, 51, 57, 9, 70, 6, 35], ⟨46, true, (137067/1000000)⟩⟩, ⟨.polynomial 12, [69, 43, 53, 61, 10, 13, 39], ⟨379, true, (198221/1000000)⟩⟩, ⟨.polynomial 13, [69, 1, 5], ⟨34, true, (341889/1000000)⟩⟩, ⟨.polynomial 33, [70, 26, 5], ⟨39, true, (355949/1000000)⟩⟩, ⟨.polynomial 15, [4, 67, 50], ⟨14, true, (649/2000)⟩⟩, ⟨.polynomial 17, [55, 3, 47], ⟨139, true, (384221/1000000)⟩⟩, ⟨.polynomial 21, [10, 43], ⟨69, true, (33981/200000)⟩⟩, ⟨.polynomial 22, [12, 38], ⟨469, true, (33133/200000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (33133/200000)⟩, ⟨69, true, (33981/200000)⟩, ⟨139, true, (384221/1000000)⟩, ⟨14, true, (649/2000)⟩, ⟨39, true, (355949/1000000)⟩, ⟨34, true, (341889/1000000)⟩, ⟨379, true, (198221/1000000)⟩, ⟨46, true, (137067/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [14], ⟨145, false, (132371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [49, 39, 24, 76, 69, 7, 21], ⟨679, true, (120039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [49, 61, 24, 77, 7, 16], ⟨346, true, (114477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [50, 62, 25, 78, 7, 5], ⟨369, true, (52149/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [49, 54, 72, 75, 9, 18, 65], ⟨347, true, (11869/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [50, 55, 73, 76, 12, 18, 5], ⟨467, true, (188777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 3, 71, 73, 85, 23, 9], ⟨16, true, (80321/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 4, 72, 74, 26, 23, 15], ⟨67, true, (34371/250000)⟩⟩]
def state7 : List Endpoint := [⟨67, true, (34371/250000)⟩, ⟨16, true, (80321/500000)⟩, ⟨467, true, (188777/1000000)⟩, ⟨347, true, (11869/40000)⟩, ⟨369, true, (52149/500000)⟩, ⟨346, true, (114477/1000000)⟩, ⟨679, true, (120039/1000000)⟩, ⟨145, false, (132371/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨67, true, (34371/250000)⟩, ⟨16, true, (80321/500000)⟩, ⟨467, true, (188777/1000000)⟩, ⟨347, true, (11869/40000)⟩, ⟨369, true, (52149/500000)⟩, ⟨346, true, (114477/1000000)⟩, ⟨679, true, (120039/1000000)⟩, ⟨145, false, (132371/250000)⟩, ⟨69, true, (33981/200000)⟩, ⟨139, true, (384221/1000000)⟩, ⟨46, true, (137067/1000000)⟩, ⟨27, true, (12923/125000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 15, 27, 28, 31, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 89, 90] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 23, [49, 10, 5], ⟨34, true, (10767/31250)⟩⟩, ⟨.polynomial 24, [50, 2, 36], ⟨13, true, (173321/500000)⟩⟩, ⟨.polynomial 25, [51, 2, 35], ⟨37, true, (80871/250000)⟩⟩, ⟨.polynomial 26, [52, 11, 7], ⟨39, true, (367203/1000000)⟩⟩, ⟨.polynomial 27, [7, 38, 34], ⟨134, true, (19309/40000)⟩⟩, ⟨.polynomial 28, [35, 7, 32], ⟨146, true, (374777/1000000)⟩⟩, ⟨.polynomial 29, [33, 32, 12], ⟨169, true, (306039/1000000)⟩⟩, ⟨.polynomial 0, [6, 42, 56, 2, 30], ⟨346, true, (116571/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (116571/1000000)⟩, ⟨169, true, (306039/1000000)⟩, ⟨146, true, (374777/1000000)⟩, ⟨134, true, (19309/40000)⟩, ⟨39, true, (367203/1000000)⟩, ⟨37, true, (80871/250000)⟩, ⟨13, true, (173321/500000)⟩, ⟨34, true, (10767/31250)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 30, [57, 17, 4, 43, 31], ⟨369, true, (26471/250000)⟩⟩, ⟨.polynomial 2, [48, 37, 45, 40, 16], ⟨359, true, (4589/40000)⟩⟩, ⟨.polynomial 31, [5, 38, 19, 42, 27], ⟨149, true, (105359/1000000)⟩⟩, ⟨.polynomial 32, [6, 55, 0, 8, 48, 58, 27], ⟨47, true, (143357/1000000)⟩⟩, ⟨.polynomial 9, [65, 47, 53, 10, 63, 7, 31], ⟨46, true, (139507/1000000)⟩⟩, ⟨.polynomial 12, [63, 39, 49, 57, 11, 25, 35], ⟨379, true, (198953/1000000)⟩⟩, ⟨.polynomial 13, [63, 1, 6], ⟨34, true, (174539/500000)⟩⟩, ⟨.polynomial 33, [64, 23, 6], ⟨39, true, (368789/1000000)⟩⟩]
def state9 : List Endpoint := [⟨39, true, (368789/1000000)⟩, ⟨34, true, (174539/500000)⟩, ⟨379, true, (198953/1000000)⟩, ⟨46, true, (139507/1000000)⟩, ⟨47, true, (143357/1000000)⟩, ⟨149, true, (105359/1000000)⟩, ⟨359, true, (4589/40000)⟩, ⟨369, true, (26471/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [4, 63, 46], ⟨14, true, (329357/1000000)⟩⟩, ⟨.polynomial 17, [51, 3, 43], ⟨139, true, (384953/1000000)⟩⟩, ⟨.polynomial 21, [11, 39], ⟨69, true, (176381/1000000)⟩⟩, ⟨.polynomial 22, [13, 34], ⟨469, true, (177669/1000000)⟩⟩, ⟨.polynomial 34, [15], ⟨145, false, (20691/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [44, 56, 22, 70, 6, 16], ⟨346, true, (11721/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [45, 57, 23, 71, 6, 4], ⟨369, true, (10621/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [44, 49, 67, 70, 8, 18, 60], ⟨347, true, (300887/1000000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (300887/1000000)⟩, ⟨369, true, (10621/100000)⟩, ⟨346, true, (11721/100000)⟩, ⟨145, false, (20691/40000)⟩, ⟨469, true, (177669/1000000)⟩, ⟨69, true, (176381/1000000)⟩, ⟨139, true, (384953/1000000)⟩, ⟨14, true, (329357/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [45, 50, 68, 71, 11, 18, 4], ⟨467, true, (198179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [45, 3, 66, 68, 77, 23, 8], ⟨16, true, (81023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [46, 4, 67, 69, 37, 23, 14], ⟨67, true, (140031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 57, 61, 3, 17, 58, 55], ⟨579, true, (19061/200000)⟩⟩, ⟨.polynomial 23, [77, 15, 6], ⟨34, true, (349717/1000000)⟩⟩, ⟨.polynomial 24, [78, 3, 64], ⟨13, true, (174023/500000)⟩⟩, ⟨.polynomial 25, [79, 3, 63], ⟨37, true, (326031/1000000)⟩⟩, ⟨.polynomial 26, [80, 12, 8], ⟨39, true, (375591/1000000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (375591/1000000)⟩, ⟨37, true, (326031/1000000)⟩, ⟨13, true, (174023/500000)⟩, ⟨34, true, (349717/1000000)⟩, ⟨579, true, (19061/200000)⟩, ⟨67, true, (140031/1000000)⟩, ⟨16, true, (81023/500000)⟩, ⟨467, true, (198179/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨39, true, (375591/1000000)⟩, ⟨37, true, (326031/1000000)⟩, ⟨13, true, (174023/500000)⟩, ⟨34, true, (349717/1000000)⟩, ⟨579, true, (19061/200000)⟩, ⟨16, true, (81023/500000)⟩, ⟨467, true, (198179/1000000)⟩, ⟨347, true, (300887/1000000)⟩, ⟨145, false, (20691/40000)⟩, ⟨139, true, (384953/1000000)⟩, ⟨27, true, (12923/125000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 11, 14, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [7, 32, 28], ⟨134, true, (486887/1000000)⟩⟩, ⟨.polynomial 28, [29, 7, 26], ⟨146, true, (384179/1000000)⟩⟩, ⟨.polynomial 0, [5, 35, 49, 1, 23], ⟨346, true, (58943/500000)⟩⟩, ⟨.polynomial 2, [40, 29, 37, 32, 11], ⟨359, true, (117433/1000000)⟩⟩, ⟨.polynomial 31, [3, 30, 13, 34, 19], ⟨149, true, (6619/62500)⟩⟩, ⟨.polynomial 35, [5, 31, 49, 1, 19], ⟨59, true, (49053/500000)⟩⟩, ⟨.polynomial 32, [5, 48, 1, 7, 41, 51, 20], ⟨47, true, (36141/250000)⟩⟩, ⟨.polynomial 9, [58, 40, 46, 9, 56, 6, 24], ⟨46, true, (140291/1000000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (140291/1000000)⟩, ⟨47, true, (36141/250000)⟩, ⟨59, true, (49053/500000)⟩, ⟨149, true, (6619/62500)⟩, ⟨359, true, (117433/1000000)⟩, ⟨346, true, (58943/500000)⟩, ⟨146, true, (384179/1000000)⟩, ⟨134, true, (486887/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [12, 10, 50, 42, 2, 40, 22], ⟨57, true, (66343/500000)⟩⟩, ⟨.polynomial 12, [57, 33, 43, 51, 11, 13, 29], ⟨379, true, (49883/250000)⟩⟩, ⟨.polynomial 13, [57, 2, 7], ⟨34, true, (351177/1000000)⟩⟩, ⟨.polynomial 15, [4, 56, 39], ⟨14, true, (82641/250000)⟩⟩, ⟨.polynomial 16, [3, 57, 39], ⟨15, true, (159343/500000)⟩⟩, ⟨.polynomial 17, [45, 3, 37], ⟨139, true, (96383/250000)⟩⟩, ⟨.polynomial 22, [12, 27], ⟨469, true, (91063/500000)⟩⟩, ⟨.polynomial 34, [14], ⟨145, false, (513113/1000000)⟩⟩]
def state13 : List Endpoint := [⟨145, false, (513113/1000000)⟩, ⟨469, true, (91063/500000)⟩, ⟨139, true, (96383/250000)⟩, ⟨15, true, (159343/500000)⟩, ⟨14, true, (82641/250000)⟩, ⟨34, true, (351177/1000000)⟩, ⟨379, true, (49883/250000)⟩, ⟨57, true, (66343/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [37, 49, 21, 63, 5, 15], ⟨346, true, (29523/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [36, 41, 59, 62, 6, 16, 52], ⟨347, true, (30223/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [37, 42, 60, 63, 10, 16, 3], ⟨467, true, (201601/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [37, 2, 58, 60, 69, 21, 7], ⟨16, true, (81207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 3, 59, 61, 30, 21, 13], ⟨67, true, (1757/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 49, 53, 3, 17, 50, 47], ⟨579, true, (11949/125000)⟩⟩, ⟨.polynomial 23, [69, 14, 5], ⟨34, true, (351383/1000000)⟩⟩, ⟨.polynomial 24, [70, 3, 56], ⟨13, true, (174207/500000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (174207/500000)⟩, ⟨34, true, (351383/1000000)⟩, ⟨579, true, (11949/125000)⟩, ⟨67, true, (1757/12500)⟩, ⟨16, true, (81207/500000)⟩, ⟨467, true, (201601/1000000)⟩, ⟨347, true, (30223/100000)⟩, ⟨346, true, (29523/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [71, 3, 55], ⟨37, true, (2041/6250)⟩⟩, ⟨.polynomial 27, [7, 57, 53], ⟨134, true, (48823/100000)⟩⟩, ⟨.polynomial 28, [54, 7, 51], ⟨146, true, (387601/1000000)⟩⟩, ⟨.polynomial 0, [4, 60, 74, 1, 48], ⟨346, true, (11831/100000)⟩⟩, ⟨.polynomial 37, [76, 54, 15, 24, 43], ⟨59, true, (49449/500000)⟩⟩, ⟨.polynomial 2, [66, 55, 63, 58, 13], ⟨359, true, (59193/500000)⟩⟩, ⟨.polynomial 31, [4, 56, 16, 60, 45], ⟨149, true, (6633/62500)⟩⟩, ⟨.polynomial 32, [5, 73, 0, 6, 66, 76, 45], ⟨47, true, (36233/250000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (36233/250000)⟩, ⟨149, true, (6633/62500)⟩, ⟨359, true, (59193/500000)⟩, ⟨59, true, (49449/500000)⟩, ⟨346, true, (11831/100000)⟩, ⟨146, true, (387601/1000000)⟩, ⟨134, true, (48823/100000)⟩, ⟨37, true, (2041/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨47, true, (36233/250000)⟩, ⟨359, true, (59193/500000)⟩, ⟨59, true, (49449/500000)⟩, ⟨346, true, (11831/100000)⟩, ⟨146, true, (387601/1000000)⟩, ⟨134, true, (48823/100000)⟩, ⟨37, true, (2041/6250)⟩, ⟨13, true, (174207/500000)⟩, ⟨579, true, (11949/125000)⟩, ⟨16, true, (81207/500000)⟩, ⟨27, true, (12923/125000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [51, 33, 39, 7, 49, 5, 17], ⟨46, true, (35133/250000)⟩⟩, ⟨.polynomial 36, [9, 8, 43, 35, 3, 33, 15], ⟨57, true, (132989/1000000)⟩⟩, ⟨.polynomial 12, [50, 26, 36, 44, 9, 10, 22], ⟨379, true, (199737/1000000)⟩⟩, ⟨.polynomial 13, [50, 2, 6], ⟨34, true, (175921/500000)⟩⟩, ⟨.polynomial 15, [4, 49, 32], ⟨14, true, (82733/250000)⟩⟩, ⟨.polynomial 16, [3, 50, 32], ⟨15, true, (318989/1000000)⟩⟩, ⟨.polynomial 17, [38, 3, 30], ⟨139, true, (385737/1000000)⟩⟩, ⟨.polynomial 22, [11, 20], ⟨469, true, (45937/250000)⟩⟩]
def state16 : List Endpoint := [⟨469, true, (45937/250000)⟩, ⟨139, true, (385737/1000000)⟩, ⟨15, true, (318989/1000000)⟩, ⟨14, true, (82733/250000)⟩, ⟨34, true, (175921/500000)⟩, ⟨379, true, (199737/1000000)⟩, ⟨57, true, (132989/1000000)⟩, ⟨46, true, (35133/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [13], ⟨145, false, (51177/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [30, 42, 18, 56, 5, 14], ⟨346, true, (947/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [29, 34, 52, 55, 6, 15, 45], ⟨347, true, (302661/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [30, 35, 53, 56, 10, 15, 3], ⟨467, true, (202821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [30, 2, 51, 53, 62, 19, 7], ⟨16, true, (81259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [31, 3, 52, 54, 23, 19, 13], ⟨67, true, (70343/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 42, 46, 3, 15, 43, 40], ⟨579, true, (95693/1000000)⟩⟩, ⟨.polynomial 23, [62, 14, 5], ⟨34, true, (351907/1000000)⟩⟩]
def state17 : List Endpoint := [⟨34, true, (351907/1000000)⟩, ⟨579, true, (95693/1000000)⟩, ⟨67, true, (70343/500000)⟩, ⟨16, true, (81259/500000)⟩, ⟨467, true, (202821/1000000)⟩, ⟨347, true, (302661/1000000)⟩, ⟨346, true, (947/8000)⟩, ⟨145, false, (51177/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [63, 3, 49], ⟨13, true, (174259/500000)⟩⟩, ⟨.polynomial 25, [64, 3, 48], ⟨37, true, (163343/500000)⟩⟩, ⟨.polynomial 27, [7, 50, 46], ⟨134, true, (488661/1000000)⟩⟩, ⟨.polynomial 28, [47, 7, 44], ⟨146, true, (388821/1000000)⟩⟩, ⟨.polynomial 0, [4, 53, 67, 1, 41], ⟨346, true, (23689/200000)⟩⟩, ⟨.polynomial 37, [69, 47, 15, 22, 36], ⟨59, true, (19857/200000)⟩⟩, ⟨.polynomial 2, [59, 48, 56, 51, 13], ⟨359, true, (14837/125000)⟩⟩, ⟨.polynomial 31, [4, 49, 16, 53, 38], ⟨149, true, (106203/1000000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (106203/1000000)⟩, ⟨359, true, (14837/125000)⟩, ⟨59, true, (19857/200000)⟩, ⟨346, true, (23689/200000)⟩, ⟨146, true, (388821/1000000)⟩, ⟨134, true, (488661/1000000)⟩, ⟨37, true, (163343/500000)⟩, ⟨13, true, (174259/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [5, 66, 0, 6, 59, 69, 38], ⟨47, true, (29009/200000)⟩⟩, ⟨.polynomial 9, [76, 58, 64, 8, 74, 6, 42], ⟨46, true, (2197/15625)⟩⟩, ⟨.polynomial 36, [11, 9, 68, 60, 4, 58, 40], ⟨57, true, (66553/500000)⟩⟩, ⟨.polynomial 12, [75, 51, 61, 69, 10, 12, 47], ⟨379, true, (39961/200000)⟩⟩, ⟨.polynomial 13, [75, 2, 7], ⟨34, true, (352053/1000000)⟩⟩, ⟨.polynomial 15, [4, 74, 57], ⟨14, true, (66209/200000)⟩⟩, ⟨.polynomial 16, [3, 75, 57], ⟨15, true, (159553/500000)⟩⟩, ⟨.polynomial 17, [63, 3, 55], ⟨139, true, (77161/200000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (77161/200000)⟩, ⟨15, true, (159553/500000)⟩, ⟨14, true, (66209/200000)⟩, ⟨34, true, (352053/1000000)⟩, ⟨379, true, (39961/200000)⟩, ⟨57, true, (66553/500000)⟩, ⟨46, true, (2197/15625)⟩, ⟨47, true, (29009/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 22, [12, 45], ⟨469, true, (184327/1000000)⟩⟩, ⟨.polynomial 34, [14], ⟨145, false, (511339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [55, 67, 21, 81, 5, 15], ⟨346, true, (59233/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [54, 59, 77, 80, 6, 16, 70], ⟨347, true, (302799/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [55, 60, 78, 81, 10, 16, 3], ⟨467, true, (813/4000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 2, 76, 78, 87, 20, 7], ⟨16, true, (40637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 3, 77, 79, 48, 20, 13], ⟨67, true, (1759/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 67, 71, 3, 16, 68, 65], ⟨579, true, (47863/500000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (47863/500000)⟩, ⟨67, true, (1759/12500)⟩, ⟨16, true, (40637/250000)⟩, ⟨467, true, (813/4000)⟩, ⟨347, true, (302799/1000000)⟩, ⟨346, true, (59233/500000)⟩, ⟨145, false, (511339/1000000)⟩, ⟨469, true, (184327/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨579, true, (47863/500000)⟩, ⟨67, true, (1759/12500)⟩, ⟨16, true, (40637/250000)⟩, ⟨467, true, (813/4000)⟩, ⟨347, true, (302799/1000000)⟩, ⟨346, true, (59233/500000)⟩, ⟨145, false, (511339/1000000)⟩, ⟨139, true, (77161/200000)⟩, ⟨15, true, (159553/500000)⟩, ⟨46, true, (2197/15625)⟩, ⟨359, true, (14837/125000)⟩, ⟨27, true, (12923/125000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 17, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [48, 9, 5], ⟨34, true, (176037/500000)⟩⟩, ⟨.polynomial 24, [49, 3, 35], ⟨13, true, (87137/250000)⟩⟩, ⟨.polynomial 25, [50, 3, 34], ⟨37, true, (1021/3125)⟩⟩, ⟨.polynomial 27, [7, 36, 32], ⟨134, true, (488799/1000000)⟩⟩, ⟨.polynomial 28, [33, 7, 30], ⟨146, true, (1557/4000)⟩⟩, ⟨.polynomial 0, [4, 39, 53, 1, 27], ⟨346, true, (14811/125000)⟩⟩, ⟨.polynomial 37, [55, 33, 14, 16, 22], ⟨59, true, (49707/500000)⟩⟩, ⟨.polynomial 2, [45, 34, 42, 37, 13], ⟨359, true, (29699/250000)⟩⟩]
def state21 : List Endpoint := [⟨359, true, (29699/250000)⟩, ⟨59, true, (49707/500000)⟩, ⟨346, true, (14811/125000)⟩, ⟨146, true, (1557/4000)⟩, ⟨134, true, (488799/1000000)⟩, ⟨37, true, (1021/3125)⟩, ⟨13, true, (87137/250000)⟩, ⟨34, true, (176037/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [4, 35, 15, 39, 24], ⟨149, true, (106227/1000000)⟩⟩, ⟨.polynomial 32, [5, 52, 0, 6, 45, 55, 24], ⟨47, true, (3627/25000)⟩⟩, ⟨.polynomial 9, [62, 44, 50, 8, 60, 6, 28], ⟨46, true, (140631/1000000)⟩⟩, ⟨.polynomial 36, [11, 9, 54, 46, 4, 44, 26], ⟨57, true, (16643/125000)⟩⟩, ⟨.polynomial 12, [61, 37, 47, 55, 10, 12, 33], ⟨379, true, (199827/1000000)⟩⟩, ⟨.polynomial 13, [61, 2, 7], ⟨34, true, (352119/1000000)⟩⟩, ⟨.polynomial 15, [4, 60, 43], ⟨14, true, (8277/25000)⟩⟩, ⟨.polynomial 16, [3, 61, 43], ⟨15, true, (39893/125000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (39893/125000)⟩, ⟨14, true, (8277/25000)⟩, ⟨34, true, (352119/1000000)⟩, ⟨379, true, (199827/1000000)⟩, ⟨57, true, (16643/125000)⟩, ⟨46, true, (140631/1000000)⟩, ⟨47, true, (3627/25000)⟩, ⟨149, true, (106227/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [49, 3, 41], ⟨139, true, (385827/1000000)⟩⟩, ⟨.polynomial 22, [12, 31], ⟨469, true, (18453/100000)⟩⟩, ⟨.polynomial 34, [14], ⟨145, false, (511201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [41, 53, 21, 67, 5, 15], ⟨346, true, (59247/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [40, 45, 63, 66, 6, 16, 56], ⟨347, true, (302843/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [41, 46, 64, 67, 10, 16, 3], ⟨467, true, (203399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [41, 2, 62, 64, 73, 20, 7], ⟨16, true, (162557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 3, 63, 65, 34, 20, 13], ⟨67, true, (14073/100000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (14073/100000)⟩, ⟨16, true, (162557/1000000)⟩, ⟨467, true, (203399/1000000)⟩, ⟨347, true, (302843/1000000)⟩, ⟨346, true, (59247/500000)⟩, ⟨145, false, (511201/1000000)⟩, ⟨469, true, (18453/100000)⟩, ⟨139, true, (385827/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [41, 53, 57, 3, 16, 54, 51], ⟨579, true, (95737/1000000)⟩⟩, ⟨.polynomial 23, [73, 14, 5], ⟨34, true, (2817/8000)⟩⟩, ⟨.polynomial 24, [74, 3, 60], ⟨13, true, (348557/1000000)⟩⟩, ⟨.polynomial 25, [75, 3, 59], ⟨37, true, (32673/100000)⟩⟩, ⟨.polynomial 27, [7, 61, 57], ⟨134, true, (488843/1000000)⟩⟩, ⟨.polynomial 28, [58, 7, 55], ⟨146, true, (389399/1000000)⟩⟩, ⟨.polynomial 0, [4, 64, 78, 1, 52], ⟨346, true, (118501/1000000)⟩⟩, ⟨.polynomial 37, [80, 58, 15, 23, 47], ⟨59, true, (19891/200000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (19891/200000)⟩, ⟨346, true, (118501/1000000)⟩, ⟨146, true, (389399/1000000)⟩, ⟨134, true, (488843/1000000)⟩, ⟨37, true, (32673/100000)⟩, ⟨13, true, (348557/1000000)⟩, ⟨34, true, (2817/8000)⟩, ⟨579, true, (95737/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨59, true, (19891/200000)⟩, ⟨346, true, (118501/1000000)⟩, ⟨146, true, (389399/1000000)⟩, ⟨134, true, (488843/1000000)⟩, ⟨37, true, (32673/100000)⟩, ⟨13, true, (348557/1000000)⟩, ⟨579, true, (95737/1000000)⟩, ⟨16, true, (162557/1000000)⟩, ⟨145, false, (511201/1000000)⟩, ⟨139, true, (385827/1000000)⟩, ⟨27, true, (12923/125000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 9, 13, 15, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 2, [37, 26, 34, 29, 8], ⟨359, true, (29707/250000)⟩⟩, ⟨.polynomial 31, [4, 27, 10, 31, 16], ⟨149, true, (53117/500000)⟩⟩, ⟨.polynomial 32, [5, 44, 0, 6, 37, 47, 16], ⟨47, true, (145091/1000000)⟩⟩, ⟨.polynomial 9, [54, 36, 42, 8, 52, 6, 20], ⟨46, true, (140639/1000000)⟩⟩, ⟨.polynomial 36, [10, 9, 46, 38, 4, 36, 18], ⟨57, true, (133157/1000000)⟩⟩, ⟨.polynomial 12, [53, 29, 39, 47, 10, 11, 25], ⟨379, true, (99917/500000)⟩⟩, ⟨.polynomial 13, [53, 2, 7], ⟨34, true, (17607/50000)⟩⟩, ⟨.polynomial 15, [4, 52, 35], ⟨14, true, (331091/1000000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (331091/1000000)⟩, ⟨34, true, (17607/50000)⟩, ⟨379, true, (99917/500000)⟩, ⟨57, true, (133157/1000000)⟩, ⟨46, true, (140639/1000000)⟩, ⟨47, true, (145091/1000000)⟩, ⟨149, true, (53117/500000)⟩, ⟨359, true, (29707/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 16, [3, 53, 35], ⟨15, true, (319157/1000000)⟩⟩, ⟨.polynomial 17, [41, 3, 33], ⟨139, true, (192917/500000)⟩⟩, ⟨.polynomial 22, [12, 23], ⟨469, true, (184601/1000000)⟩⟩, ⟨.polynomial 34, [14], ⟨145, false, (511157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [34, 24, 23, 59, 54, 6, 18], ⟨679, true, (120573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [34, 46, 20, 60, 6, 16], ⟨346, true, (14813/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [33, 38, 56, 59, 7, 17, 49], ⟨347, true, (302857/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [34, 39, 57, 60, 11, 17, 4], ⟨467, true, (203451/1000000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (203451/1000000)⟩, ⟨347, true, (302857/1000000)⟩, ⟨346, true, (14813/125000)⟩, ⟨679, true, (120573/1000000)⟩, ⟨145, false, (511157/1000000)⟩, ⟨469, true, (184601/1000000)⟩, ⟨139, true, (192917/500000)⟩, ⟨15, true, (319157/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [34, 2, 55, 57, 66, 21, 8], ⟨16, true, (508/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [35, 3, 56, 58, 27, 21, 14], ⟨67, true, (35183/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 46, 50, 3, 17, 47, 44], ⟨579, true, (4787/50000)⟩⟩, ⟨.polynomial 23, [66, 15, 5], ⟨34, true, (352143/1000000)⟩⟩, ⟨.polynomial 24, [67, 3, 53], ⟨13, true, (4357/12500)⟩⟩, ⟨.polynomial 25, [68, 3, 52], ⟨37, true, (81683/250000)⟩⟩, ⟨.polynomial 27, [7, 54, 50], ⟨134, true, (488857/1000000)⟩⟩, ⟨.polynomial 28, [51, 7, 48], ⟨146, true, (389451/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (389451/1000000)⟩, ⟨134, true, (488857/1000000)⟩, ⟨37, true, (81683/250000)⟩, ⟨13, true, (4357/12500)⟩, ⟨34, true, (352143/1000000)⟩, ⟨579, true, (4787/50000)⟩, ⟨67, true, (35183/250000)⟩, ⟨16, true, (508/3125)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [49, 48, 11], ⟨169, true, (306573/1000000)⟩⟩, ⟨.polynomial 0, [5, 58, 72, 2, 46], ⟨346, true, (59253/500000)⟩⟩, ⟨.polynomial 37, [74, 52, 17, 25, 41], ⟨59, true, (99469/1000000)⟩⟩, ⟨.polynomial 2, [64, 53, 61, 56, 15], ⟨359, true, (118839/1000000)⟩⟩, ⟨.polynomial 31, [5, 54, 18, 58, 43], ⟨149, true, (106237/1000000)⟩⟩, ⟨.polynomial 38, [69, 76, 5, 81, 68, 8, 52], ⟨126, true, (136507/1000000)⟩⟩, ⟨.polynomial 32, [7, 72, 1, 8, 65, 75, 44], ⟨47, true, (29019/200000)⟩⟩, ⟨.polynomial 9, [82, 64, 70, 10, 80, 8, 48], ⟨46, true, (140641/1000000)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (140641/1000000)⟩, ⟨47, true, (29019/200000)⟩, ⟨126, true, (136507/1000000)⟩, ⟨149, true, (106237/1000000)⟩, ⟨359, true, (118839/1000000)⟩, ⟨59, true, (99469/1000000)⟩, ⟨346, true, (59253/500000)⟩, ⟨169, true, (306573/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨46, true, (140641/1000000)⟩, ⟨47, true, (29019/200000)⟩, ⟨126, true, (136507/1000000)⟩, ⟨359, true, (118839/1000000)⟩, ⟨59, true, (99469/1000000)⟩, ⟨346, true, (59253/500000)⟩, ⟨169, true, (306573/1000000)⟩, ⟨146, true, (389451/1000000)⟩, ⟨134, true, (488857/1000000)⟩, ⟨13, true, (4357/12500)⟩, ⟨579, true, (4787/50000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [10, 9, 38, 31, 4, 29, 14], ⟨57, true, (133161/1000000)⟩⟩, ⟨.polynomial 13, [44, 1, 6], ⟨34, true, (352147/1000000)⟩⟩, ⟨.polynomial 15, [3, 43, 28], ⟨14, true, (66219/200000)⟩⟩, ⟨.polynomial 16, [2, 44, 28], ⟨15, true, (319161/1000000)⟩⟩, ⟨.polynomial 22, [11, 17], ⟨469, true, (1477/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [23, 27, 43, 46, 50, 7, 39], ⟨267, true, (20467/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [24, 28, 44, 47, 4, 14, 38], ⟨347, true, (302861/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [25, 29, 45, 48, 7, 14, 2], ⟨467, true, (50867/250000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (50867/250000)⟩, ⟨347, true, (302861/1000000)⟩, ⟨267, true, (20467/200000)⟩, ⟨469, true, (1477/8000)⟩, ⟨15, true, (319161/1000000)⟩, ⟨14, true, (66219/200000)⟩, ⟨34, true, (352147/1000000)⟩, ⟨57, true, (133161/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [25, 13, 43, 45, 54, 17, 5], ⟨16, true, (162561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [25, 35, 38, 2, 12, 36, 33], ⟨579, true, (95741/1000000)⟩⟩, ⟨.polynomial 24, [53, 1, 40], ⟨13, true, (348561/1000000)⟩⟩, ⟨.polynomial 39, [48, 5, 39], ⟨237, true, (57667/200000)⟩⟩, ⟨.polynomial 28, [38, 4, 35], ⟨146, true, (97367/250000)⟩⟩, ⟨.polynomial 37, [57, 37, 9, 16, 28], ⟨59, true, (99473/1000000)⟩⟩, ⟨.polynomial 38, [50, 57, 1, 61, 49, 3, 35], ⟨126, true, (136509/1000000)⟩⟩, ⟨.polynomial 36, [5, 4, 53, 46, 1, 44, 29], ⟨57, true, (66581/500000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (66581/500000)⟩, ⟨126, true, (136509/1000000)⟩, ⟨59, true, (99473/1000000)⟩, ⟨146, true, (97367/250000)⟩, ⟨237, true, (57667/200000)⟩, ⟨13, true, (348561/1000000)⟩, ⟨579, true, (95741/1000000)⟩, ⟨16, true, (162561/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨57, true, (66581/500000)⟩, ⟨126, true, (136509/1000000)⟩, ⟨237, true, (57667/200000)⟩, ⟨13, true, (348561/1000000)⟩, ⟨579, true, (95741/1000000)⟩, ⟨16, true, (162561/1000000)⟩, ⟨169, true, (306573/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 4, 5, 6, 7, 22, 27, 28, 34, 35, 36, 38, 39, 40, 42, 46, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [28, 12, 17, 22, 3, 4, 10], ⟨379, true, (199837/1000000)⟩⟩, ⟨.polynomial 40, [22, 2, 17], ⟨123, true, (322509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [13, 10, 9, 29, 24, 1, 6], ⟨679, true, (60287/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [12, 15, 25, 28, 32, 4, 22], ⟨267, true, (1599/15625)⟩⟩]
def state31 : List Endpoint := [⟨267, true, (1599/15625)⟩, ⟨679, true, (60287/500000)⟩, ⟨123, true, (322509/1000000)⟩, ⟨379, true, (199837/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-322509/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-306573/1000000),[])]
def factor4 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-162561/1000000),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-57667/200000),[])]
def factor7 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-1599/15625),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-60287/500000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-66581/500000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,2,3,7) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(-1,[0, 1]), (1,[2, 9]), (1,[0, 8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (322509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((322509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (306573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((306573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (162561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((162561/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (57667/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((57667/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (1599/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((1599/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (60287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((60287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (66581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((66581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((68033/500000),(30161/100000)), ((36973/250000),(143747/500000)), ((334979/500000),(205609/250000)), ((144889/250000),(764903/1000000)), ((334979/500000),(205609/250000)), ((308723/500000),(764903/1000000)), ((54007/125000),(54823/100000)), ((157229/1000000),(52747/200000)), ((72251/500000),(286111/1000000)), ((1981/4000),(686441/1000000)), ((439333/500000),1), ((126277/500000),(123631/250000)), ((53357/125000),(31657/55000)), ((921617/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(508541/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((43301/200000),(161721/250000)), ((31/251),(515901/1000000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨0,12,true,(370523/1000000)⟩, ⟨1,1,false,(508541/1000000)⟩, ⟨2,4,true,(151977/250000)⟩, ⟨2,5,false,(204049/250000)⟩, ⟨2,13,true,(879949/1000000)⟩, ⟨3,7,false,(515901/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(508483/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((51163/200000),(629921/1000000)), ((31/251),(491557/1000000)), ((134259/1000000),(19051/40000)), ((382921/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨4,6,true,(5867/25000)⟩, ⟨5,6,false,(629921/1000000)⟩, ⟨5,7,false,(491557/1000000)⟩, ⟨6,1,false,(508483/1000000)⟩, ⟨6,9,true,(382921/1000000)⟩, ⟨7,8,true,(134259/1000000)⟩, ⟨8,6,true,(51163/200000)⟩, ⟨9,8,false,(19051/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(445713/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((88279/250000),(629921/1000000)), ((31/251),(400311/1000000)), ((134259/1000000),(355217/1000000)), ((461527/1000000),(150383/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨10,9,false,(150383/200000)⟩, ⟨11,9,true,(40969/100000)⟩, ⟨12,7,false,(106057/250000)⟩, ⟨13,8,false,(355217/1000000)⟩, ⟨13,9,true,(461527/1000000)⟩, ⟨14,1,false,(445713/1000000)⟩, ⟨14,6,true,(88279/250000)⟩, ⟨14,7,false,(400311/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((135037/1000000),(445713/1000000)), ((151977/250000),(865741/1000000)), ((107519/250000),(203051/250000)), ((151977/250000),(865741/1000000)), ((76029/125000),(203051/250000)), ((88279/250000),(629921/1000000)), ((31/251),(400311/1000000)), ((134259/1000000),(355217/1000000)), ((461527/1000000),(150383/200000)), ((702049/1000000),1), ((31/251),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨15,3,false,(204049/250000)⟩, ⟨16,2,true,(151977/250000)⟩, ⟨17,2,false,(865741/1000000)⟩, ⟨18,4,false,(865741/1000000)⟩, ⟨19,3,false,(203051/250000)⟩, ⟨20,5,false,(203051/250000)⟩, ⟨21,1,true,(135037/1000000)⟩, ⟨22,3,true,(107519/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(85231/200000)), ((151977/250000),(865741/1000000)), ((538843/1000000),(203051/250000)), ((151977/250000),(865741/1000000)), ((76029/125000),(203051/250000)), ((88279/250000),(629921/1000000)), ((31/251),(400311/1000000)), ((134259/1000000),(355217/1000000)), ((461527/1000000),(150383/200000)), ((354441/500000),1), ((103133/500000),(31657/55000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨23,11,true,(63607/500000)⟩, ⟨24,1,false,(85231/200000)⟩, ⟨24,3,true,(538843/1000000)⟩, ⟨24,10,true,(354441/500000)⟩, ⟨25,0,true,(63637/500000)⟩, ⟨26,1,true,(6789/50000)⟩, ⟨27,11,true,(103133/500000)⟩, ⟨0,0,false,(163739/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(85231/200000)), ((151977/250000),(846519/1000000)), ((538843/1000000),(203051/250000)), ((64703/100000),(865741/1000000)), ((153/250),(797121/1000000)), ((88279/250000),(629921/1000000)), ((31/251),(400311/1000000)), ((134259/1000000),(355217/1000000)), ((461527/1000000),(150383/200000)), ((410993/500000),1), ((103133/500000),(115003/200000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup5 : List Cut := [⟨0,5,true,(153/250)⟩, ⟨0,12,true,(20367/50000)⟩, ⟨28,2,false,(846519/1000000)⟩, ⟨28,10,true,(410993/500000)⟩, ⟨28,11,false,(115003/200000)⟩, ⟨2,4,true,(64703/100000)⟩, ⟨2,5,false,(797121/1000000)⟩, ⟨2,13,true,(45099/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(85231/200000)), ((151977/250000),(846519/1000000)), ((538843/1000000),(203051/250000)), ((64703/100000),(865741/1000000)), ((153/250),(797121/1000000)), ((88279/250000),(147723/250000)), ((29659/200000),(1419/4000)), ((138837/1000000),(62503/200000)), ((475717/1000000),(709479/1000000)), ((410993/500000),1), ((103133/500000),(115003/200000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup6 : List Cut := [⟨29,7,true,(130849/1000000)⟩, ⟨5,6,false,(147723/250000)⟩, ⟨5,7,false,(1419/4000)⟩, ⟨7,8,true,(138837/1000000)⟩, ⟨10,9,false,(709479/1000000)⟩, ⟨30,7,true,(29659/200000)⟩, ⟨13,8,false,(62503/200000)⟩, ⟨13,9,true,(475717/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((130849/1000000),(163739/500000)), ((6789/50000),(44929/125000)), ((64703/100000),(842601/1000000)), ((538843/1000000),(797121/1000000)), ((64703/100000),(846519/1000000)), ((153/250),(797121/1000000)), ((16323/40000),(147723/250000)), ((29659/200000),(320109/1000000)), ((138837/1000000),(62503/200000)), ((475717/1000000),(709479/1000000)), ((410993/500000),1), ((103133/500000),(115003/200000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup7 : List Cut := [⟨14,1,false,(44929/125000)⟩, ⟨14,6,true,(16323/40000)⟩, ⟨14,7,false,(320109/1000000)⟩, ⟨15,3,false,(797121/1000000)⟩, ⟨16,2,true,(64703/100000)⟩, ⟨16,4,false,(846519/1000000)⟩, ⟨31,0,true,(130849/1000000)⟩, ⟨17,2,false,(842601/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((1659/12500),(163739/500000)), ((28457/200000),(44929/125000)), ((64703/100000),(842601/1000000)), ((56107/100000),(24573/31250)), ((64703/100000),(842601/1000000)), ((153/250),(24573/31250)), ((16323/40000),(147723/250000)), ((29659/200000),(320109/1000000)), ((138837/1000000),(62503/200000)), ((475717/1000000),(709479/1000000)), ((410993/500000),1), ((103133/500000),(533643/1000000)), ((20367/50000),(31657/55000)), ((45099/50000),1)]
def cutGroup8 : List Cut := [⟨17,11,false,(533643/1000000)⟩, ⟨18,4,false,(842601/1000000)⟩, ⟨19,3,false,(24573/31250)⟩, ⟨20,5,false,(24573/31250)⟩, ⟨21,1,true,(141879/1000000)⟩, ⟨24,3,true,(56107/100000)⟩, ⟨25,0,true,(1659/12500)⟩, ⟨26,1,true,(28457/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((1659/12500),(30161/100000)), ((28457/200000),(44929/125000)), ((64703/100000),(206443/250000)), ((56107/100000),(24573/31250)), ((334979/500000),(842601/1000000)), ((308723/500000),(24573/31250)), ((16323/40000),(147723/250000)), ((29659/200000),(320109/1000000)), ((138837/1000000),(62503/200000)), ((475717/1000000),(709479/1000000)), ((439333/500000),1), ((126277/500000),(261429/500000)), ((53357/125000),(31657/55000)), ((45099/50000),1)]
def cutGroup9 : List Cut := [⟨27,11,true,(126277/500000)⟩, ⟨0,0,false,(30161/100000)⟩, ⟨0,5,true,(308723/500000)⟩, ⟨0,12,true,(53357/125000)⟩, ⟨28,2,false,(206443/250000)⟩, ⟨28,10,true,(439333/500000)⟩, ⟨28,11,false,(261429/500000)⟩, ⟨2,4,true,(334979/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((1659/12500),(30161/100000)), ((28457/200000),(44929/125000)), ((326261/500000),(206443/250000)), ((56107/100000),(24573/31250)), ((334979/500000),(842601/1000000)), ((308723/500000),(388153/500000)), ((16323/40000),(54823/100000)), ((29659/200000),(140027/500000)), ((72251/500000),(62503/200000)), ((60757/125000),(686441/1000000)), ((439333/500000),1), ((126277/500000),(261429/500000)), ((53357/125000),(31657/55000)), ((921617/1000000),1)]
def cutGroup10 : List Cut := [⟨2,5,false,(388153/500000)⟩, ⟨2,13,true,(921617/1000000)⟩, ⟨5,2,true,(326261/500000)⟩, ⟨5,6,false,(54823/100000)⟩, ⟨5,7,false,(140027/500000)⟩, ⟨7,8,true,(72251/500000)⟩, ⟨32,9,true,(60757/125000)⟩, ⟨10,9,false,(686441/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((1659/12500),(30161/100000)), ((28457/200000),(143747/500000)), ((326261/500000),(206443/250000)), ((561301/1000000),(388153/500000)), ((334979/500000),(842601/1000000)), ((308723/500000),(388153/500000)), ((54007/125000),(54823/100000)), ((157229/1000000),(52747/200000)), ((72251/500000),(286111/1000000)), ((492351/1000000),(686441/1000000)), ((439333/500000),1), ((126277/500000),(261429/500000)), ((53357/125000),(31657/55000)), ((921617/1000000),1)]
def cutGroup11 : List Cut := [⟨30,7,true,(157229/1000000)⟩, ⟨13,8,false,(286111/1000000)⟩, ⟨13,9,true,(492351/1000000)⟩, ⟨14,1,false,(143747/500000)⟩, ⟨14,3,true,(561301/1000000)⟩, ⟨14,6,true,(54007/125000)⟩, ⟨14,7,false,(52747/200000)⟩, ⟨15,3,false,(388153/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((68033/500000),(30161/100000)), ((28457/200000),(143747/500000)), ((334979/500000),(205609/250000)), ((561301/1000000),(764903/1000000)), ((334979/500000),(205609/250000)), ((308723/500000),(764903/1000000)), ((54007/125000),(54823/100000)), ((157229/1000000),(52747/200000)), ((72251/500000),(286111/1000000)), ((492351/1000000),(686441/1000000)), ((439333/500000),1), ((126277/500000),(123631/250000)), ((53357/125000),(31657/55000)), ((921617/1000000),1)]
def cutGroup12 : List Cut := [⟨16,2,true,(334979/500000)⟩, ⟨16,4,false,(206443/250000)⟩, ⟨31,0,true,(68033/500000)⟩, ⟨17,2,false,(205609/250000)⟩, ⟨17,11,false,(123631/250000)⟩, ⟨18,4,false,(205609/250000)⟩, ⟨19,3,false,(764903/1000000)⟩, ⟨20,5,false,(764903/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨21,1,true,(36973/250000)⟩, ⟨33,9,true,(1981/4000)⟩, ⟨24,3,true,(144889/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  exact coordinate_bounds p hbox hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8665695767/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-61086776477/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-182818671551/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-57475033393/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-316282359243/1000000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-347907163/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-240668373/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((41538941933/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-157442879071/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-146563607591/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) false) := by
    apply Bracket.fact_intro (2,7,9) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
            [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((62079/1000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1902/15625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-383847/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3329385653/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-155926922319/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-798474050703/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-90002366503/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-32433464743/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-55374544183/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-1160914687821/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((-33273214569/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (7,8,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨158, false, (42665894807/62500000000)⟩, ⟨148, false, (512349/1000000)⟩, ⟨146, false, (303837/500000)⟩, ⟨145, false, (10342902501/25000000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨134, false, (764903/1000000)⟩, ⟨289, false, (97706815743/125000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨127, false, (207243260129/1000000000000)⟩, ⟨258, false, (180064535859/250000000000)⟩, ⟨125, false, (348336370313/500000000000)⟩, ⟨248, false, (109144170423/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨245, false, (68692689663/125000000000)⟩, ⟨239, false, (42159/62500)⟩, ⟨236, false, (2223760773/12500000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨235, false, (42159/62500)⟩, ⟨234, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨18, false, (628837/1000000)⟩, ⟨15, false, (129294546733/250000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨38, false, (57533677313/125000000000)⟩, ⟨13, false, (129294546733/250000000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨29, false, (205911291763/550000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨24, false, (217401978871/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (90002366503/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96928578671/250000000000)⟩, ⟨479, true, (798474050703/5500000000000)⟩, ⟨469, true, (155926922319/550000000000)⟩, ⟨149, true, (78357/500000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (181765188801/1000000000000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (21574761649/50000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14657097499/25000000000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (117559890859/250000000000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30327642617/50000000000)⟩, ⟨245, true, (151663629687/500000000000)⟩, ⟨89, true, (2385577038841/5500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (182818671551/687500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (4264338713/31250000000)⟩, ⟨49, true, (19433918499/55000000000)⟩, ⟨45, true, (79340289563/250000000000)⟩, ⟨39, true, (272061343933/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (334979/500000)⟩, ⟨34, true, (21659283671/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (42665894807/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((42665894807/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (512349/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((512349/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (303837/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((303837/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (10342902501/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((10342902501/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (921273200173/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((921273200173/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (84548344329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((84548344329/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (764903/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((764903/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (97706815743/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((97706815743/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (2793192800149/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((2793192800149/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (181229027233/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((181229027233/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (207243260129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((207243260129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (180064535859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((180064535859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (348336370313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((348336370313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (109144170423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((109144170423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (764903/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((764903/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (68692689663/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((68692689663/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (42159/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((42159/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (2223760773/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((2223760773/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (32247545577/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((32247545577/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (42159/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((42159/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (32247545577/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((32247545577/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (1809735719/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((1809735719/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (628837/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((628837/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (129294546733/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((129294546733/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (628837/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((628837/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (57533677313/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((57533677313/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (129294546733/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((129294546733/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (205609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((205609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (170659710437/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((170659710437/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (205911291763/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((205911291763/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (199687801/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((199687801/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (90393432239/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((90393432239/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (217401978871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((217401978871/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (90002366503/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-90002366503/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (96928578671/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-96928578671/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,9) false (798474050703/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
              [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-798474050703/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (155926922319/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-155926922319/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,9) false (78357/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 true
              [(-1,[13]), (-1,[5, 12]), (1,[5]), (1,[3, 12])] ((-78357/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (181765188801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-181765188801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (235097/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-235097/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (21574761649/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-21574761649/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (334979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-334979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (843457513761/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-843457513761/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (14657097499/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-14657097499/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (44391/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-44391/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (117559890859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-117559890859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1199820615981/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1199820615981/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (30327642617/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-30327642617/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (151663629687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-151663629687/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (2385577038841/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-2385577038841/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (182818671551/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-182818671551/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (4264338713/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4264338713/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,9) true (19433918499/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-19433918499/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (79340289563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-79340289563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (272061343933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-272061343933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (334979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-334979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21659283671/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21659283671/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [[(-1,[24, 268]), (1,[26, 248]), (-1,[28, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(-1,[26, 136]), (-1,[36, 126]), (1,[16, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(1,[26, 368]), (-1,[36, 268]), (-1,[68, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,2,3,4,8⟩
def clause : Clause := [[(1,[236, 468]), (-1,[246, 368]), (-1,[268, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (-1,[268, 469]), (1,[269, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 9 2 4 1 7
def clause : Clause := [[(-1,[124, 79]), (-1,[147, 29]), (-1,[127, 49]), (1,[247, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 9 2 5 1 7
def clause : Clause := [[(-1,[125, 79]), (-1,[157, 29]), (-1,[127, 59]), (1,[257, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 1 0 4 7 9
def clause : Clause := [[(1,[47, 129]), (-1,[479, 12]), (-1,[79, 124]), (-1,[49, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 7 0 2 4 6
def clause : Clause := [[(-1,[24, 167]), (-1,[246, 17]), (1,[46, 127]), (-1,[26, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(-1,[24]), (1,[46]), (1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(1,[46]), (-1,[68]), (-1,[48]), (1,[468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (74529/62500)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨2,4,5,6,8⟩
def clause : Clause := [[(-1,[245, 268]), (-1,[246, 258]), (1,[248, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,4,5,7,8⟩
def clause : Clause := [[(-1,[245, 278]), (1,[247, 258]), (-1,[248, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,2,7,8,9⟩
def clause : Clause := [[(-1,[257, 589]), (-1,[258, 579]), (1,[259, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(-1,[12, 136]), (-1,[13, 126]), (1,[16, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(-1,[145, 167]), (1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(-1,[26, 146]), (1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,0,2,5,1⟩
def clause : Clause := [[(-1,[26, 156]), (1,[56, 126]), (-1,[16, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,0,2,1,9⟩
def clause : Clause := [[(-1,[26, 169]), (-1,[16, 269]), (1,[69, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(-1,[36, 146]), (-1,[46, 136]), (1,[16, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (1,[256, 468]), (-1,[268, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(1,[126, 689]), (-1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(1,[346, 678]), (-1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (1,[17, 279]), (-1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(1,[57, 179]), (-1,[17, 579]), (-1,[79, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,4,5,8⟩
def clause : Clause := [[(1,[247, 578]), (-1,[257, 478]), (-1,[278, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨8,4,5,1,6⟩
def clause : Clause := [[(-1,[458, 168]), (1,[148, 568]), (-1,[468, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,4,5,6,7⟩
def clause : Clause := [[(-1,[458, 678]), (-1,[468, 578]), (1,[478, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(-1,[458, 689]), (-1,[468, 589]), (1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,0,2,5,7⟩
def clause : Clause := [[(-1,[29, 579]), (1,[59, 279]), (-1,[79, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 2 4 1 6 7
def clause : Clause := [[(1,[146, 27]), (-1,[167, 24]), (-1,[467, 12]), (-1,[147, 26])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 5 2 4 1 6
def clause : Clause := [[(1,[124, 56]), (-1,[146, 25]), (-1,[126, 45]), (-1,[246, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 5 2 4 7 8
def clause : Clause := [[(1,[247, 58]), (-1,[478, 25]), (-1,[278, 45]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 5 4 1 6 7
def clause : Clause := [[(-1,[146, 57]), (-1,[167, 45]), (1,[467, 15]), (-1,[147, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 6 2 3 4 8
def clause : Clause := [[(-1,[234, 68]), (1,[348, 26]), (-1,[248, 36]), (1,[238, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(-1,[145, 79]), (-1,[159, 47]), (1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 9 2 4 5 7
def clause : Clause := [[(-1,[245, 79]), (-1,[457, 29]), (1,[257, 49]), (-1,[247, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 9 2 4 1 8
def clause : Clause := [[(1,[124, 89]), (-1,[148, 29]), (-1,[128, 49]), (-1,[248, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (-1,[167, 245]), (1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 6 0 4 8 9
def clause : Clause := [[(1,[48, 269]), (-1,[489, 26]), (-1,[89, 246]), (-1,[49, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (-1,[158, 246]), (1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (-1,[589, 246]), (1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 7 4 5 1 8
def clause : Clause := [[(-1,[145, 278]), (1,[158, 247]), (-1,[148, 257]), (-1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 2 8 0 3 4 7
def clause : Clause := [[(1,[34, 278]), (-1,[347, 28]), (-1,[47, 238]), (-1,[37, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (-1,[136, 258]), (1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 0 5 1 8
def clause : Clause := [[(-1,[15, 368]), (-1,[158, 36]), (1,[18, 356]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 6 0 5 7 9
def clause : Clause := [[(1,[57, 369]), (-1,[579, 36]), (-1,[79, 356]), (-1,[59, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(-1,[246, 378]), (1,[468, 237]), (-1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 4 5 2 3 1 6
def clause : Clause := [[(1,[123, 456]), (-1,[136, 245]), (-1,[126, 345]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (1,[279, 14]), (-1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 4 6 0 5 1 7
def clause : Clause := [[(1,[15, 467]), (-1,[157, 46]), (-1,[17, 456]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 6 8 0 2 3 1
def clause : Clause := [[(1,[23, 168]), (-1,[123, 68]), (-1,[13, 268]), (1,[12, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [[(-1,[245, 168]), (-1,[145, 268]), (-1,[125, 468]), (1,[124, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 7 9 0 2 3 1
def clause : Clause := [[(-1,[23, 179]), (-1,[123, 79]), (1,[13, 279]), (-1,[12, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 7 9 0 2 1 8
def clause : Clause := [[(-1,[12, 789]), (-1,[128, 79]), (1,[18, 279]), (-1,[28, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (0,2,1,8)
def clause : Clause := [[(1,[12]), (-1,[18]), (-1,[28]), (1,[128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(-1,[34]), (-1,[14]), (1,[13]), (1,[134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 1 5 4 8 3 false (121/250) (38/125) (38/125) (74529/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (121/250) (235097/1000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (235097/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-235097/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 70, 50], ⟨13, true, (161229/500000)⟩⟩, ⟨.polynomial 0, [27, 77, 51], ⟨16, false, (331179/1000000)⟩⟩, ⟨.polynomial 1, [15, 63, 58], ⟨468, false, (250577/1000000)⟩⟩, ⟨.polynomial 2, [60, 59, 39], ⟨258, true, (91501/250000)⟩⟩, ⟨.polynomial 3, [85, 68, 83, 72, 26], ⟨29, true, (46983/250000)⟩⟩, ⟨.polynomial 3, [86, 69, 84, 73, 34], ⟨18, true, (157831/500000)⟩⟩, ⟨.polynomial 4, [87, 66, 85, 68, 15], ⟨24, true, (134619/500000)⟩⟩, ⟨.polynomial 4, [88, 67, 86, 69, 39], ⟨128, true, (448881/1000000)⟩⟩]
def state0 : List Endpoint := [⟨128, true, (448881/1000000)⟩, ⟨24, true, (134619/500000)⟩, ⟨18, true, (157831/500000)⟩, ⟨29, true, (46983/250000)⟩, ⟨258, true, (91501/250000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨16, false, (331179/1000000)⟩, ⟨13, true, (161229/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 5, [1, 64, 87, 69, 21], ⟨26, true, (58393/500000)⟩⟩, ⟨.polynomial 5, [2, 65, 88, 70, 39], ⟨248, true, (319161/1000000)⟩⟩, ⟨.polynomial 6, [89, 69, 5, 0, 42], ⟨289, true, (417907/1000000)⟩⟩, ⟨.polynomial 7, [92, 7, 90, 69, 20], ⟨25, true, (227937/1000000)⟩⟩, ⟨.polynomial 8, [74, 68, 73, 4, 25], ⟨126, true, (224829/1000000)⟩⟩, ⟨.polynomial 9, [74, 2, 72, 69, 26], ⟨269, true, (181963/1000000)⟩⟩, ⟨.polynomial 10, [91, 67, 88, 69, 42], ⟨358, true, (40961/250000)⟩⟩, ⟨.polynomial 11, [93, 65, 91, 69, 41], ⟨346, true, (183323/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (183323/1000000)⟩, ⟨358, true, (40961/250000)⟩, ⟨269, true, (181963/1000000)⟩, ⟨126, true, (224829/1000000)⟩, ⟨25, true, (227937/1000000)⟩, ⟨289, true, (417907/1000000)⟩, ⟨248, true, (319161/1000000)⟩, ⟨26, true, (58393/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 12, [90, 68, 89, 69, 44], ⟨389, true, (49871/250000)⟩⟩, ⟨.polynomial 13, [16, 2, 91, 68, 44], ⟨138, true, (291513/1000000)⟩⟩, ⟨.polynomial 14, [94, 66, 91, 68, 44], ⟨369, true, (175437/1000000)⟩⟩, ⟨.polynomial 15, [9, 62, 78, 63, 34], ⟨489, true, (127847/1000000)⟩⟩, ⟨.polynomial 16, [83, 57, 78, 63, 23], ⟨259, true, (173891/1000000)⟩⟩, ⟨.polynomial 17, [76, 58, 72, 64, 24], ⟨359, true, (47629/250000)⟩⟩, ⟨.polynomial 18, [103, 63, 90, 84, 30], ⟨14, true, (1131/3125)⟩⟩, ⟨.polynomial 19, [0, 60, 91, 69, 46], ⟨149, true, (191907/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (191907/1000000)⟩, ⟨14, true, (1131/3125)⟩, ⟨359, true, (47629/250000)⟩, ⟨259, true, (173891/1000000)⟩, ⟨489, true, (127847/1000000)⟩, ⟨369, true, (175437/1000000)⟩, ⟨138, true, (291513/1000000)⟩, ⟨389, true, (49871/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [18, 61, 92, 62, 47], ⟨189, true, (265921/1000000)⟩⟩, ⟨.polynomial 21, [87, 59, 12, 67, 27], ⟨127, true, (31809/250000)⟩⟩, ⟨.polynomial 21, [88, 60, 13, 68, 36], ⟨146, true, (9327/25000)⟩⟩, ⟨.polynomial 22, [78, 69, 76, 73, 33], ⟨157, true, (2751/25000)⟩⟩, ⟨.polynomial 23, [19, 78, 104, 15, 45], ⟨16, true, (178583/1000000)⟩⟩, ⟨.polynomial 23, [20, 79, 105, 16, 27], ⟨236, true, (9593/100000)⟩⟩, ⟨.polynomial 24, [106, 86, 97, 0, 60], ⟨368, true, (109987/1000000)⟩⟩, ⟨.polynomial 25, [61, 28, 98, 92, 87], ⟨46, false, (84357/250000)⟩⟩]
def state3 : List Endpoint := [⟨46, false, (84357/250000)⟩, ⟨368, true, (109987/1000000)⟩, ⟨236, true, (9593/100000)⟩, ⟨16, true, (178583/1000000)⟩, ⟨157, true, (2751/25000)⟩, ⟨146, true, (9327/25000)⟩, ⟨127, true, (31809/250000)⟩, ⟨189, true, (265921/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 26, [3, 88, 99, 19, 62], ⟨168, true, (234849/1000000)⟩⟩, ⟨.polynomial 27, [100, 19, 99, 89, 63], ⟨689, true, (260737/1000000)⟩⟩, ⟨.polynomial 28, [95, 3, 90, 18, 31], ⟨236, true, (5443/50000)⟩⟩, ⟨.polynomial 29, [96, 2, 91, 8, 32], ⟨126, true, (56407/250000)⟩⟩, ⟨.polynomial 30, [97, 2, 92, 76, 33], ⟨269, true, (201991/1000000)⟩⟩, ⟨.polynomial 31, [110, 74, 105, 15, 41], ⟨59, true, (154857/1000000)⟩⟩, ⟨.polynomial 32, [101, 112, 82, 120, 28, 115, 66], ⟨258, true, (224937/500000)⟩⟩, ⟨.polynomial 33, [29, 112, 19, 121, 98, 113, 67], ⟨289, true, (90027/200000)⟩⟩]
def state4 : List Endpoint := [⟨289, true, (90027/200000)⟩, ⟨258, true, (224937/500000)⟩, ⟨59, true, (154857/1000000)⟩, ⟨269, true, (201991/1000000)⟩, ⟨126, true, (56407/250000)⟩, ⟨236, true, (5443/50000)⟩, ⟨689, true, (260737/1000000)⟩, ⟨168, true, (234849/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 34, [102, 105, 82, 35, 14, 111, 61], ⟨247, true, (328349/1000000)⟩⟩, ⟨.polynomial 35, [99, 106, 13, 36, 15, 3, 62], ⟨257, true, (232397/1000000)⟩⟩, ⟨.polynomial 36, [15, 107, 76, 113, 84, 108, 63], ⟨467, true, (10199/40000)⟩⟩, ⟨.polynomial 37, [42, 104, 93, 36, 119, 105, 63], ⟨16, true, (215979/1000000)⟩⟩, ⟨.polynomial 38, [120, 3, 91, 37, 119, 105, 64], ⟨67, true, (158001/1000000)⟩⟩, ⟨.polynomial 39, [84, 126, 110, 107, 116, 19, 53], ⟨47, true, (45237/200000)⟩⟩, ⟨.polynomial 40, [101, 37, 118, 11, 123, 107, 74], ⟨256, true, (172259/1000000)⟩⟩, ⟨.polynomial 41, [40, 97, 108, 46, 38, 101, 65], ⟨46, true, (119677/500000)⟩⟩]
def state5 : List Endpoint := [⟨46, true, (119677/500000)⟩, ⟨256, true, (172259/1000000)⟩, ⟨47, true, (45237/200000)⟩, ⟨67, true, (158001/1000000)⟩, ⟨16, true, (215979/1000000)⟩, ⟨467, true, (10199/40000)⟩, ⟨257, true, (232397/1000000)⟩, ⟨247, true, (328349/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨46, true, (119677/500000)⟩, ⟨256, true, (172259/1000000)⟩, ⟨47, true, (45237/200000)⟩, ⟨67, true, (158001/1000000)⟩, ⟨16, true, (215979/1000000)⟩, ⟨467, true, (10199/40000)⟩, ⟨257, true, (232397/1000000)⟩, ⟨289, true, (90027/200000)⟩, ⟨258, true, (224937/500000)⟩, ⟨59, true, (154857/1000000)⟩, ⟨269, true, (201991/1000000)⟩, ⟨126, true, (56407/250000)⟩, ⟨236, true, (5443/50000)⟩, ⟨46, false, (84357/250000)⟩, ⟨368, true, (109987/1000000)⟩, ⟨157, true, (2751/25000)⟩, ⟨189, true, (265921/1000000)⟩, ⟨149, true, (191907/1000000)⟩, ⟨14, true, (1131/3125)⟩, ⟨359, true, (47629/250000)⟩, ⟨259, true, (173891/1000000)⟩, ⟨489, true, (127847/1000000)⟩, ⟨369, true, (175437/1000000)⟩, ⟨138, true, (291513/1000000)⟩, ⟨389, true, (49871/250000)⟩, ⟨346, true, (183323/1000000)⟩, ⟨358, true, (40961/250000)⟩, ⟨25, true, (227937/1000000)⟩, ⟨248, true, (319161/1000000)⟩, ⟨26, true, (58393/500000)⟩, ⟨24, true, (134619/500000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨16, false, (331179/1000000)⟩, ⟨13, true, (161229/500000)⟩, ⟨158, false, (42665894807/62500000000)⟩, ⟨148, false, (512349/1000000)⟩, ⟨145, false, (10342902501/25000000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨134, false, (764903/1000000)⟩, ⟨289, false, (97706815743/125000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨258, false, (180064535859/250000000000)⟩, ⟨125, false, (348336370313/500000000000)⟩, ⟨248, false, (109144170423/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨239, false, (42159/62500)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨235, false, (42159/62500)⟩, ⟨234, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨15, false, (129294546733/250000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨38, false, (57533677313/125000000000)⟩, ⟨13, false, (129294546733/250000000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨24, false, (217401978871/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (96928578671/250000000000)⟩, ⟨469, true, (155926922319/550000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (181765188801/1000000000000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (21574761649/50000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14657097499/25000000000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30327642617/50000000000)⟩, ⟨245, true, (151663629687/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨45, true, (79340289563/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (334979/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 41, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 109, 110, 111, 113, 115, 116, 117, 120, 124, 125, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 42, [63, 33, 86, 76, 9, 74, 37], ⟨57, true, (39811/250000)⟩⟩, ⟨.polynomial 43, [32, 49, 82, 80, 29, 76, 84], ⟨138, false, (121187/250000)⟩⟩, ⟨.polynomial 43, [85, 25, 83, 81, 30, 77, 50], ⟨468, true, (215747/1000000)⟩⟩, ⟨.polynomial 44, [4, 26, 84, 79, 11, 78, 51], ⟨568, true, (29917/100000)⟩⟩, ⟨.polynomial 45, [85, 77, 11, 79, 14, 27, 52], ⟨689, true, (273033/1000000)⟩⟩, ⟨.polynomial 46, [69, 7, 93, 75, 14, 72, 57], ⟨479, true, (6663/40000)⟩⟩, ⟨.polynomial 47, [36, 68, 89, 95, 35, 73, 19], ⟨127, true, (5281/40000)⟩⟩, ⟨.polynomial 48, [91, 94, 25, 88, 101, 4, 67], ⟨168, true, (63323/250000)⟩⟩]
def state6 : List Endpoint := [⟨168, true, (63323/250000)⟩, ⟨127, true, (5281/40000)⟩, ⟨479, true, (6663/40000)⟩, ⟨689, true, (273033/1000000)⟩, ⟨568, true, (29917/100000)⟩, ⟨468, true, (215747/1000000)⟩, ⟨138, false, (121187/250000)⟩, ⟨57, true, (39811/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 49, [38, 69, 92, 94, 102, 2, 61], ⟨279, true, (154157/1000000)⟩⟩, ⟨.polynomial 50, [101, 70, 85, 95, 42, 72, 61], ⟨379, true, (298931/1000000)⟩⟩, ⟨.polynomial 51, [95, 71, 81, 1, 94, 73, 54], ⟨479, true, (86741/500000)⟩⟩, ⟨.polynomial 52, [69, 24, 94], ⟨24, false, (404179/1000000)⟩⟩, ⟨.polynomial 53, [41, 99, 93], ⟨28, true, (151393/500000)⟩⟩, ⟨.polynomial 54, [104, 13, 38], ⟨34, true, (515677/1000000)⟩⟩, ⟨.polynomial 55, [105, 18, 89], ⟨13, true, (401979/1000000)⟩⟩, ⟨.polynomial 56, [106, 18, 87], ⟨37, true, (344001/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (344001/1000000)⟩, ⟨13, true, (401979/1000000)⟩, ⟨34, true, (515677/1000000)⟩, ⟨28, true, (151393/500000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨479, true, (86741/500000)⟩, ⟨379, true, (298931/1000000)⟩, ⟨279, true, (154157/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 57, [107, 103, 30], ⟨38, true, (295987/1000000)⟩⟩, ⟨.polynomial 58, [19, 106, 84], ⟨14, true, (82437/200000)⟩⟩, ⟨.polynomial 59, [31, 105, 49], ⟨48, false, (99001/200000)⟩⟩, ⟨.polynomial 60, [18, 108, 34], ⟨15, true, (90571/250000)⟩⟩, ⟨.polynomial 61, [32, 30, 42], ⟨239, true, (30393/62500)⟩⟩, ⟨.polynomial 62, [104, 102, 18], ⟨248, true, (401747/1000000)⟩⟩, ⟨.polynomial 63, [28, 15, 37], ⟨125, true, (237231/500000)⟩⟩, ⟨.polynomial 64, [24, 104, 19], ⟨258, true, (564429/1000000)⟩⟩]
def state8 : List Endpoint := [⟨258, true, (564429/1000000)⟩, ⟨125, true, (237231/500000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨239, true, (30393/62500)⟩, ⟨15, true, (90571/250000)⟩, ⟨48, false, (99001/200000)⟩, ⟨14, true, (82437/200000)⟩, ⟨38, true, (295987/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 65, [35, 105, 16], ⟨128, true, (7149/12500)⟩⟩, ⟨.polynomial 65, [36, 67, 106], ⟨168, false, (406289/1000000)⟩⟩, ⟨.polynomial 66, [107, 36, 21], ⟨289, true, (71003/125000)⟩⟩, ⟨.polynomial 67, [101, 17, 88], ⟨139, true, (484931/1000000)⟩⟩, ⟨.polynomial 68, [95, 33, 90], ⟨146, true, (17639/40000)⟩⟩, ⟨.polynomial 69, [0, 26, 3], ⟨148, true, (250433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 2,1, false⟩, [85, 105, 34, 121, 124, 78], ⟨126, false, (78419/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [86, 106, 35, 122, 17, 110], ⟨346, true, (49539/250000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (49539/250000)⟩, ⟨126, false, (78419/250000)⟩, ⟨148, true, (250433/1000000)⟩, ⟨146, true, (17639/40000)⟩, ⟨139, true, (484931/1000000)⟩, ⟨289, true, (71003/125000)⟩, ⟨168, false, (406289/1000000)⟩, ⟨128, true, (7149/12500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [87, 107, 36, 123, 122, 112, 103], ⟨456, true, (26631/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [87, 47, 120, 124, 13, 109, 98], ⟨156, true, (429589/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [85, 95, 120, 123, 64, 118, 116], ⟨247, true, (398833/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [86, 96, 121, 124, 62, 12, 55], ⟨257, true, (265007/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [87, 97, 122, 125, 23, 11, 9], ⟨278, true, (440089/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [88, 98, 123, 126, 23, 116, 114], ⟨347, true, (216119/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [89, 99, 124, 127, 130, 114, 57], ⟨357, true, (87379/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [90, 100, 125, 128, 22, 62, 63], ⟨378, true, (123963/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (123963/500000)⟩, ⟨357, true, (87379/200000)⟩, ⟨347, true, (216119/500000)⟩, ⟨278, true, (440089/1000000)⟩, ⟨257, true, (265007/1000000)⟩, ⟨247, true, (398833/1000000)⟩, ⟨156, true, (429589/1000000)⟩, ⟨456, true, (26631/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨378, true, (123963/500000)⟩, ⟨357, true, (87379/200000)⟩, ⟨347, true, (216119/500000)⟩, ⟨278, true, (440089/1000000)⟩, ⟨257, true, (265007/1000000)⟩, ⟨247, true, (398833/1000000)⟩, ⟨156, true, (429589/1000000)⟩, ⟨456, true, (26631/125000)⟩, ⟨346, true, (49539/250000)⟩, ⟨126, false, (78419/250000)⟩, ⟨148, true, (250433/1000000)⟩, ⟨146, true, (17639/40000)⟩, ⟨139, true, (484931/1000000)⟩, ⟨289, true, (71003/125000)⟩, ⟨128, true, (7149/12500)⟩, ⟨258, true, (564429/1000000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨239, true, (30393/62500)⟩, ⟨48, false, (99001/200000)⟩, ⟨14, true, (82437/200000)⟩, ⟨37, true, (344001/1000000)⟩, ⟨13, true, (401979/1000000)⟩, ⟨28, true, (151393/500000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨479, true, (86741/500000)⟩, ⟨379, true, (298931/1000000)⟩, ⟨279, true, (154157/1000000)⟩, ⟨168, true, (63323/250000)⟩, ⟨127, true, (5281/40000)⟩, ⟨689, true, (273033/1000000)⟩, ⟨568, true, (29917/100000)⟩, ⟨468, true, (215747/1000000)⟩, ⟨138, false, (121187/250000)⟩, ⟨57, true, (39811/250000)⟩, ⟨46, true, (119677/500000)⟩, ⟨269, true, (201991/1000000)⟩, ⟨126, true, (56407/250000)⟩, ⟨236, true, (5443/50000)⟩, ⟨46, false, (84357/250000)⟩, ⟨189, true, (265921/1000000)⟩, ⟨149, true, (191907/1000000)⟩, ⟨359, true, (47629/250000)⟩, ⟨489, true, (127847/1000000)⟩, ⟨389, true, (49871/250000)⟩, ⟨358, true, (40961/250000)⟩, ⟨25, true, (227937/1000000)⟩, ⟨24, true, (134619/500000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨16, false, (331179/1000000)⟩, ⟨158, false, (42665894807/62500000000)⟩, ⟨148, false, (512349/1000000)⟩, ⟨145, false, (10342902501/25000000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨134, false, (764903/1000000)⟩, ⟨289, false, (97706815743/125000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨258, false, (180064535859/250000000000)⟩, ⟨125, false, (348336370313/500000000000)⟩, ⟨248, false, (109144170423/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨239, false, (42159/62500)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨235, false, (42159/62500)⟩, ⟨234, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨15, false, (129294546733/250000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (155926922319/550000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30327642617/50000000000)⟩, ⟨245, true, (151663629687/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨45, true, (79340289563/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (334979/500000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 50, 51, 52, 53, 56, 57, 59, 61, 64, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [66, 73, 93, 95, 96, 80, 78], ⟨457, true, (187159/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [67, 74, 94, 96, 35, 12, 77], ⟨467, true, (302503/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, false⟩, [68, 75, 95, 97, 96, 29, 31], ⟨678, true, (45111/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 11, 93, 40, 48, 101, 99], ⟨56, true, (81619/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 12, 94, 41, 104, 25, 23], ⟨16, true, (43207/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 13, 95, 42, 9, 6, 4], ⟨567, true, (26207/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [71, 14, 96, 43, 32, 31, 30], ⟨679, true, (184329/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 3,9, false⟩, [70, 90, 43, 44, 24, 19], ⟨369, true, (47491/250000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (47491/250000)⟩, ⟨679, true, (184329/1000000)⟩, ⟨567, true, (26207/100000)⟩, ⟨16, true, (43207/200000)⟩, ⟨56, true, (81619/250000)⟩, ⟨678, true, (45111/250000)⟩, ⟨467, true, (302503/1000000)⟩, ⟨457, true, (187159/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 91, 44, 45, 97, 93, 48], ⟨469, true, (286161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 92, 45, 46, 22, 52, 48], ⟨689, true, (279929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,7, true⟩, [72, 2, 45, 47, 109, 30, 103], ⟨67, true, (168161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,2, false⟩, [71, 42, 99, 101, 57, 33], ⟨26, true, (121853/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,5, true⟩, [72, 43, 100, 102, 104, 27], ⟨256, true, (3697/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [73, 44, 101, 103, 104, 27], ⟨126, true, (251039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,7, true⟩, [74, 45, 102, 104, 19, 17], ⟨267, true, (44677/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [75, 46, 103, 105, 104, 28], ⟨269, true, (213941/1000000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (213941/1000000)⟩, ⟨267, true, (44677/250000)⟩, ⟨126, true, (251039/1000000)⟩, ⟨256, true, (3697/20000)⟩, ⟨26, true, (121853/1000000)⟩, ⟨67, true, (168161/1000000)⟩, ⟨689, true, (279929/1000000)⟩, ⟨469, true, (286161/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 3,4, true⟩, [76, 47, 104, 106, 81, 102], ⟨346, false, (276329/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,5, true⟩, [77, 48, 105, 107, 81, 104, 61], ⟨356, false, (314433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 3,9, true⟩, [78, 49, 106, 108, 80, 103, 61], ⟨369, false, (27933/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [79, 50, 107, 109, 80, 69], ⟨146, false, (137041/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,8, false⟩, [80, 51, 108, 110, 78, 99], ⟨568, false, (393587/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [77, 94, 47, 49, 37, 31, 63], ⟨478, true, (43043/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 5,1, true⟩, [77, 12, 6, 110, 81, 71, 97], ⟨156, false, (299441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [77, 100, 105, 25, 64, 101, 98], ⟨579, true, (13107/125000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (13107/125000)⟩, ⟨156, false, (299441/500000)⟩, ⟨478, true, (43043/200000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨146, false, (137041/250000)⟩, ⟨369, false, (27933/100000)⟩, ⟨356, false, (314433/1000000)⟩, ⟨346, false, (276329/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (13107/125000)⟩, ⟨156, false, (299441/500000)⟩, ⟨478, true, (43043/200000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨146, false, (137041/250000)⟩, ⟨369, false, (27933/100000)⟩, ⟨356, false, (314433/1000000)⟩, ⟨346, false, (276329/1000000)⟩, ⟨269, true, (213941/1000000)⟩, ⟨267, true, (44677/250000)⟩, ⟨126, true, (251039/1000000)⟩, ⟨256, true, (3697/20000)⟩, ⟨26, true, (121853/1000000)⟩, ⟨67, true, (168161/1000000)⟩, ⟨689, true, (279929/1000000)⟩, ⟨469, true, (286161/1000000)⟩, ⟨679, true, (184329/1000000)⟩, ⟨567, true, (26207/100000)⟩, ⟨16, true, (43207/200000)⟩, ⟨56, true, (81619/250000)⟩, ⟨678, true, (45111/250000)⟩, ⟨467, true, (302503/1000000)⟩, ⟨457, true, (187159/1000000)⟩, ⟨378, true, (123963/500000)⟩, ⟨357, true, (87379/200000)⟩, ⟨347, true, (216119/500000)⟩, ⟨257, true, (265007/1000000)⟩, ⟨247, true, (398833/1000000)⟩, ⟨156, true, (429589/1000000)⟩, ⟨456, true, (26631/125000)⟩, ⟨346, true, (49539/250000)⟩, ⟨126, false, (78419/250000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨48, false, (99001/200000)⟩, ⟨14, true, (82437/200000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨279, true, (154157/1000000)⟩, ⟨168, true, (63323/250000)⟩, ⟨568, true, (29917/100000)⟩, ⟨468, true, (215747/1000000)⟩, ⟨138, false, (121187/250000)⟩, ⟨57, true, (39811/250000)⟩, ⟨236, true, (5443/50000)⟩, ⟨46, false, (84357/250000)⟩, ⟨24, true, (134619/500000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨16, false, (331179/1000000)⟩, ⟨158, false, (42665894807/62500000000)⟩, ⟨145, false, (10342902501/25000000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨258, false, (180064535859/250000000000)⟩, ⟨125, false, (348336370313/500000000000)⟩, ⟨248, false, (109144170423/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨15, false, (129294546733/250000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (30327642617/50000000000)⟩, ⟨245, true, (151663629687/500000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (79340289563/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 40, 42, 43, 47, 50, 51, 54, 55, 56, 57, 61, 62, 70, 71, 72, 73, 75, 76, 77, 80, 81, 82, 83, 84, 85, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [4, 66, 21, 68, 44, 88, 12], ⟨27, true, (25559/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [5, 67, 22, 69, 87, 60, 20], ⟨57, false, (232461/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [6, 68, 23, 70, 36, 20], ⟨17, true, (53291/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [7, 69, 24, 71, 59, 84], ⟨247, false, (489583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [8, 70, 25, 72, 87, 58, 15], ⟨257, false, (377459/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 71, 26, 73, 87, 15], ⟨127, true, (18187/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, true⟩, [10, 72, 27, 74, 86, 57, 14], ⟨279, false, (112607/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [11, 73, 28, 75, 83, 56, 12], ⟨379, false, (17521/40000)⟩⟩]
def state14 : List Endpoint := [⟨379, false, (17521/40000)⟩, ⟨279, false, (112607/500000)⟩, ⟨127, true, (18187/125000)⟩, ⟨257, false, (377459/1000000)⟩, ⟨247, false, (489583/1000000)⟩, ⟨17, true, (53291/500000)⟩, ⟨57, false, (232461/1000000)⟩, ⟨27, true, (25559/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [12, 74, 29, 76, 12], ⟨467, false, (90541/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [13, 75, 30, 77, 80, 37], ⟨157, true, (1762/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,8, false⟩, [14, 76, 31, 78, 80, 57, 13], ⟨578, false, (502017/1000000)⟩⟩, ⟨.polynomial 70, [86, 51], ⟨158, true, (397613/1000000)⟩⟩, ⟨.polynomial 71, [24, 97, 91], ⟨28, true, (307853/1000000)⟩⟩, ⟨.polynomial 0, [100, 31, 87], ⟨13, true, (80407/200000)⟩⟩, ⟨.polynomial 72, [101, 27, 86], ⟨37, true, (354161/1000000)⟩⟩, ⟨.polynomial 73, [56, 12, 5], ⟨15, true, (189297/500000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (189297/500000)⟩, ⟨37, true, (354161/1000000)⟩, ⟨13, true, (80407/200000)⟩, ⟨28, true, (307853/1000000)⟩, ⟨158, true, (397613/1000000)⟩, ⟨578, false, (502017/1000000)⟩, ⟨157, true, (1762/15625)⟩, ⟨467, false, (90541/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 74, [13, 100, 81], ⟨19, true, (146291/500000)⟩⟩, ⟨.polynomial 75, [59, 98, 47], ⟨234, true, (25001/62500)⟩⟩, ⟨.polynomial 76, [45, 12, 86], ⟨124, true, (637329/1000000)⟩⟩, ⟨.polynomial 77, [45, 13, 9], ⟨125, true, (523271/1000000)⟩⟩, ⟨.polynomial 2, [31, 99, 58], ⟨258, true, (28851/50000)⟩⟩, ⟨.polynomial 78, [31, 100, 58], ⟨128, true, (597331/1000000)⟩⟩, ⟨.polynomial 79, [16, 58, 87], ⟨129, true, (392653/1000000)⟩⟩, ⟨.polynomial 80, [32, 102, 43], ⟨278, true, (56519/125000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (56519/125000)⟩, ⟨129, true, (392653/1000000)⟩, ⟨128, true, (597331/1000000)⟩, ⟨258, true, (28851/50000)⟩, ⟨125, true, (523271/1000000)⟩, ⟨124, true, (637329/1000000)⟩, ⟨234, true, (25001/62500)⟩, ⟨19, true, (146291/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 81, [103, 32, 38], ⟨289, true, (58687/100000)⟩⟩, ⟨.polynomial 82, [50, 98, 93], ⟨134, true, (309119/500000)⟩⟩, ⟨.polynomial 83, [94, 47, 92], ⟨146, true, (488503/1000000)⟩⟩, ⟨.polynomial 84, [17, 44, 93], ⟨156, true, (233919/500000)⟩⟩, ⟨.polynomial 85, [94, 93, 44], ⟨169, true, (370329/1000000)⟩⟩, ⟨.polynomial 4, [117, 61, 16, 10, 81], ⟨24, true, (322197/1000000)⟩⟩, ⟨.polynomial 5, [0, 109, 17, 111, 85], ⟨26, true, (134213/1000000)⟩⟩, ⟨.polynomial 7, [119, 10, 18, 11, 83], ⟨25, true, (59249/200000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (59249/200000)⟩, ⟨26, true, (134213/1000000)⟩, ⟨24, true, (322197/1000000)⟩, ⟨169, true, (370329/1000000)⟩, ⟨156, true, (233919/500000)⟩, ⟨146, true, (488503/1000000)⟩, ⟨134, true, (309119/500000)⟩, ⟨289, true, (58687/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 86, [120, 7, 19, 9, 84], ⟨29, true, (242039/1000000)⟩⟩, ⟨.polynomial 87, [116, 112, 114, 12, 88], ⟨256, true, (46883/250000)⟩⟩, ⟨.polynomial 88, [30, 87, 66, 60, 10], ⟨245, false, (27221/50000)⟩⟩, ⟨.polynomial 8, [16, 114, 116, 13, 90], ⟨126, true, (8219/31250)⟩⟩, ⟨.polynomial 9, [117, 11, 116, 115, 91], ⟨269, true, (54489/250000)⟩⟩, ⟨.polynomial 89, [7, 107, 123, 69, 70], ⟨245, true, (39763/125000)⟩⟩, ⟨.polynomial 16, [0, 105, 18, 107, 86], ⟨259, true, (94567/500000)⟩⟩, ⟨.polynomial 90, [18, 108, 0, 109, 4], ⟨589, true, (130877/1000000)⟩⟩]
def state18 : List Endpoint := [⟨589, true, (130877/1000000)⟩, ⟨259, true, (94567/500000)⟩, ⟨245, true, (39763/125000)⟩, ⟨269, true, (54489/250000)⟩, ⟨126, true, (8219/31250)⟩, ⟨245, false, (27221/50000)⟩, ⟨256, true, (46883/250000)⟩, ⟨29, true, (242039/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨589, true, (130877/1000000)⟩, ⟨245, true, (39763/125000)⟩, ⟨269, true, (54489/250000)⟩, ⟨126, true, (8219/31250)⟩, ⟨256, true, (46883/250000)⟩, ⟨29, true, (242039/1000000)⟩, ⟨25, true, (59249/200000)⟩, ⟨26, true, (134213/1000000)⟩, ⟨24, true, (322197/1000000)⟩, ⟨169, true, (370329/1000000)⟩, ⟨156, true, (233919/500000)⟩, ⟨146, true, (488503/1000000)⟩, ⟨134, true, (309119/500000)⟩, ⟨278, true, (56519/125000)⟩, ⟨129, true, (392653/1000000)⟩, ⟨258, true, (28851/50000)⟩, ⟨125, true, (523271/1000000)⟩, ⟨124, true, (637329/1000000)⟩, ⟨234, true, (25001/62500)⟩, ⟨19, true, (146291/500000)⟩, ⟨15, true, (189297/500000)⟩, ⟨37, true, (354161/1000000)⟩, ⟨13, true, (80407/200000)⟩, ⟨28, true, (307853/1000000)⟩, ⟨158, true, (397613/1000000)⟩, ⟨578, false, (502017/1000000)⟩, ⟨467, false, (90541/250000)⟩, ⟨379, false, (17521/40000)⟩, ⟨279, false, (112607/500000)⟩, ⟨257, false, (377459/1000000)⟩, ⟨247, false, (489583/1000000)⟩, ⟨57, false, (232461/1000000)⟩, ⟨27, true, (25559/200000)⟩, ⟨579, true, (13107/125000)⟩, ⟨156, false, (299441/500000)⟩, ⟨478, true, (43043/200000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨146, false, (137041/250000)⟩, ⟨356, false, (314433/1000000)⟩, ⟨346, false, (276329/1000000)⟩, ⟨469, true, (286161/1000000)⟩, ⟨467, true, (302503/1000000)⟩, ⟨457, true, (187159/1000000)⟩, ⟨378, true, (123963/500000)⟩, ⟨357, true, (87379/200000)⟩, ⟨347, true, (216119/500000)⟩, ⟨257, true, (265007/1000000)⟩, ⟨247, true, (398833/1000000)⟩, ⟨456, true, (26631/125000)⟩, ⟨126, false, (78419/250000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨48, false, (99001/200000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨468, true, (215747/1000000)⟩, ⟨46, false, (84357/250000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨16, false, (331179/1000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (79340289563/250000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 55, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 75, 79, 83, 85, 86, 89, 90, 91, 92, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 128] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 91, [46, 0, 15, 33, 25], ⟨259, true, (189609/1000000)⟩⟩, ⟨.polynomial 92, [90, 78, 23, 4, 63], ⟨16, true, (221697/1000000)⟩⟩, ⟨.polynomial 21, [19, 71, 5, 73, 39], ⟨127, true, (38187/250000)⟩⟩, ⟨.polynomial 93, [77, 72, 74, 13, 40], ⟨157, true, (59629/500000)⟩⟩, ⟨.polynomial 94, [78, 13, 15, 74, 38], ⟨149, true, (44247/200000)⟩⟩, ⟨.polynomial 95, [76, 14, 0, 74, 42], ⟨179, true, (100363/1000000)⟩⟩, ⟨.polynomial 23, [13, 83, 94, 9, 62], ⟨236, true, (22309/200000)⟩⟩, ⟨.polynomial 24, [95, 89, 93, 0, 74], ⟨368, true, (119077/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (119077/1000000)⟩, ⟨236, true, (22309/200000)⟩, ⟨179, true, (100363/1000000)⟩, ⟨149, true, (44247/200000)⟩, ⟨157, true, (59629/500000)⟩, ⟨127, true, (38187/250000)⟩, ⟨16, true, (221697/1000000)⟩, ⟨259, true, (189609/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 96, [15, 19, 6, 92, 57], ⟨46, true, (137373/500000)⟩⟩, ⟨.polynomial 25, [0, 91, 95, 93, 64], ⟨26, true, (68243/500000)⟩⟩, ⟨.polynomial 97, [0, 20, 8, 14, 59], ⟨56, true, (168053/500000)⟩⟩, ⟨.polynomial 98, [0, 93, 97, 15, 78], ⟨568, true, (7621/25000)⟩⟩, ⟨.polynomial 99, [2, 21, 10, 14, 61], ⟨69, true, (315181/1000000)⟩⟩, ⟨.polynomial 27, [99, 15, 0, 95, 80], ⟨689, true, (31037/100000)⟩⟩, ⟨.polynomial 100, [102, 25, 5, 91, 53], ⟨16, true, (411/1600)⟩⟩, ⟨.polynomial 100, [103, 26, 6, 92, 71], ⟨346, true, (214331/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (214331/1000000)⟩, ⟨16, true, (411/1600)⟩, ⟨689, true, (31037/100000)⟩, ⟨69, true, (315181/1000000)⟩, ⟨568, true, (7621/25000)⟩, ⟨56, true, (168053/500000)⟩, ⟨26, true, (68243/500000)⟩, ⟨46, true, (137373/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 101, [1, 69, 102, 27, 70], ⟨168, true, (934/3125)⟩⟩, ⟨.polynomial 28, [101, 9, 99, 1, 72], ⟨236, true, (61871/500000)⟩⟩, ⟨.polynomial 102, [102, 6, 100, 66, 73], ⟨256, true, (19221/100000)⟩⟩, ⟨.polynomial 29, [103, 2, 101, 30, 74], ⟨126, true, (36529/125000)⟩⟩, ⟨.polynomial 29, [104, 3, 102, 31, 69], ⟨468, true, (116723/500000)⟩⟩, ⟨.polynomial 29, [70, 76, 103, 32, 105], ⟨168, false, (356659/1000000)⟩⟩, ⟨.polynomial 29, [71, 77, 106, 5, 104], ⟨146, false, (273141/500000)⟩⟩, ⟨.polynomial 30, [107, 9, 105, 63, 78], ⟨269, true, (110699/500000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (110699/500000)⟩, ⟨146, false, (273141/500000)⟩, ⟨168, false, (356659/1000000)⟩, ⟨468, true, (116723/500000)⟩, ⟨126, true, (36529/125000)⟩, ⟨256, true, (19221/100000)⟩, ⟨236, true, (61871/500000)⟩, ⟨168, true, (934/3125)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 103, [73, 60, 106, 34, 7], ⟨256, false, (267499/1000000)⟩⟩, ⟨.polynomial 104, [107, 34, 1, 8, 74], ⟨689, true, (320751/1000000)⟩⟩, ⟨.polynomial 105, [65, 4, 103, 5, 37], ⟨368, false, (157307/1000000)⟩⟩, ⟨.polynomial 106, [102, 6, 19, 68, 66], ⟨678, true, (208923/1000000)⟩⟩, ⟨.polynomial 107, [60, 22, 113, 25, 56], ⟨17, true, (4801/40000)⟩⟩, ⟨.polynomial 108, [50, 62, 114, 73, 56], ⟨57, true, (8877/50000)⟩⟩, ⟨.polynomial 109, [1, 63, 115, 26, 61], ⟨179, true, (2037/20000)⟩⟩, ⟨.polynomial 110, [77, 66, 44, 73, 61], ⟨578, true, (289343/1000000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (289343/1000000)⟩, ⟨179, true, (2037/20000)⟩, ⟨57, true, (8877/50000)⟩, ⟨17, true, (4801/40000)⟩, ⟨678, true, (208923/1000000)⟩, ⟨368, false, (157307/1000000)⟩, ⟨689, true, (320751/1000000)⟩, ⟨256, false, (267499/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 111, [105, 15, 11, 56, 68], ⟨148, true, (61291/200000)⟩⟩, ⟨.polynomial 112, [106, 5, 12, 1, 69], ⟨478, true, (110491/500000)⟩⟩, ⟨.polynomial 113, [107, 8, 13, 34, 70], ⟨489, true, (19177/125000)⟩⟩, ⟨.polynomial 114, [40, 68, 120, 34, 63], ⟨59, true, (95493/500000)⟩⟩, ⟨.polynomial 115, [105, 44, 77, 125, 107, 26, 13], ⟨27, true, (25917/200000)⟩⟩, ⟨.polynomial 116, [48, 43, 17, 124, 121, 57, 98], ⟨56, true, (14259/40000)⟩⟩, ⟨.polynomial 117, [4, 44, 51, 125, 88, 8, 68], ⟨58, true, (229/400)⟩⟩, ⟨.polynomial 118, [50, 9, 108, 126, 110, 1, 65], ⟨15, true, (103127/250000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (103127/250000)⟩, ⟨58, true, (229/400)⟩, ⟨56, true, (14259/40000)⟩, ⟨27, true, (25917/200000)⟩, ⟨59, true, (95493/500000)⟩, ⟨489, true, (19177/125000)⟩, ⟨478, true, (110491/500000)⟩, ⟨148, true, (61291/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨15, true, (103127/250000)⟩, ⟨58, true, (229/400)⟩, ⟨27, true, (25917/200000)⟩, ⟨59, true, (95493/500000)⟩, ⟨489, true, (19177/125000)⟩, ⟨148, true, (61291/200000)⟩, ⟨179, true, (2037/20000)⟩, ⟨17, true, (4801/40000)⟩, ⟨368, false, (157307/1000000)⟩, ⟨256, false, (267499/1000000)⟩, ⟨168, false, (356659/1000000)⟩, ⟨126, true, (36529/125000)⟩, ⟨256, true, (19221/100000)⟩, ⟨236, true, (61871/500000)⟩, ⟨16, true, (411/1600)⟩, ⟨26, true, (68243/500000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨149, true, (44247/200000)⟩, ⟨157, true, (59629/500000)⟩, ⟨127, true, (38187/250000)⟩, ⟨589, true, (130877/1000000)⟩, ⟨245, true, (39763/125000)⟩, ⟨29, true, (242039/1000000)⟩, ⟨156, true, (233919/500000)⟩, ⟨146, true, (488503/1000000)⟩, ⟨134, true, (309119/500000)⟩, ⟨278, true, (56519/125000)⟩, ⟨129, true, (392653/1000000)⟩, ⟨258, true, (28851/50000)⟩, ⟨125, true, (523271/1000000)⟩, ⟨124, true, (637329/1000000)⟩, ⟨234, true, (25001/62500)⟩, ⟨19, true, (146291/500000)⟩, ⟨37, true, (354161/1000000)⟩, ⟨13, true, (80407/200000)⟩, ⟨28, true, (307853/1000000)⟩, ⟨158, true, (397613/1000000)⟩, ⟨467, false, (90541/250000)⟩, ⟨279, false, (112607/500000)⟩, ⟨257, false, (377459/1000000)⟩, ⟨247, false, (489583/1000000)⟩, ⟨57, false, (232461/1000000)⟩, ⟨579, true, (13107/125000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨356, false, (314433/1000000)⟩, ⟨457, true, (187159/1000000)⟩, ⟨378, true, (123963/500000)⟩, ⟨347, true, (216119/500000)⟩, ⟨247, true, (398833/1000000)⟩, ⟨456, true, (26631/125000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨48, false, (99001/200000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨46, false, (84357/250000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨348, false, (84548344329/500000000000)⟩, ⟨129, false, (2793192800149/5500000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨19, false, (1809735719/5000000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨26, false, (199687801/1250000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 4, 5, 7, 9, 11, 13, 15, 18, 20, 21, 22, 25, 30, 32, 35, 36, 37, 40, 41, 45, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 66, 68, 69, 70, 71, 73, 76, 78, 82, 83, 85, 87, 88, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 119, [31, 84, 50, 85, 56, 65, 53], ⟨238, true, (140921/1000000)⟩⟩, ⟨.polynomial 120, [31, 85, 6, 16, 51, 15, 54], ⟨128, true, (302727/500000)⟩⟩, ⟨.polynomial 120, [32, 86, 7, 17, 52, 16, 60], ⟨46, true, (281821/1000000)⟩⟩, ⟨.polynomial 121, [20, 18, 30, 0, 84, 17, 62], ⟨69, true, (165333/500000)⟩⟩, ⟨.polynomial 122, [29, 88, 9, 89, 82, 18, 57], ⟨138, true, (325657/1000000)⟩⟩, ⟨.polynomial 123, [83, 1, 9, 90, 82, 89, 58], ⟨389, true, (108977/500000)⟩⟩, ⟨.polynomial 124, [36, 89, 23, 8, 87, 13, 63], ⟨47, true, (138137/500000)⟩⟩, ⟨.polynomial 125, [79, 90, 75, 0, 77, 14, 48], ⟨149, true, (1263/5000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (1263/5000)⟩, ⟨47, true, (138137/500000)⟩, ⟨389, true, (108977/500000)⟩, ⟨138, true, (325657/1000000)⟩, ⟨69, true, (165333/500000)⟩, ⟨46, true, (281821/1000000)⟩, ⟨128, true, (302727/500000)⟩, ⟨238, true, (140921/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 126, [29, 91, 53, 30, 56, 11, 47], ⟨49, true, (400189/1000000)⟩⟩, ⟨.polynomial 127, [14, 31, 7, 0, 59, 41, 68], ⟨89, true, (56741/100000)⟩⟩, ⟨.polynomial 35, [39, 93, 28, 32, 29, 13, 71], ⟨257, true, (737/2500)⟩⟩, ⟨.polynomial 128, [35, 0, 78, 32, 80, 23, 48], ⟨125, true, (264341/500000)⟩⟩, ⟨.polynomial 129, [16, 27, 2, 94, 3, 92, 63], ⟨269, true, (22409/100000)⟩⟩, ⟨.polynomial 130, [85, 93, 49, 95, 84, 24, 22], ⟨148, true, (321569/1000000)⟩⟩, ⟨.polynomial 131, [85, 1, 34, 96, 84, 94, 23], ⟨489, true, (77871/500000)⟩⟩, ⟨.polynomial 132, [87, 41, 1, 4, 86, 34, 55], ⟨158, true, (439769/1000000)⟩⟩]
def state25 : List Endpoint := [⟨158, true, (439769/1000000)⟩, ⟨489, true, (77871/500000)⟩, ⟨148, true, (321569/1000000)⟩, ⟨269, true, (22409/100000)⟩, ⟨125, true, (264341/500000)⟩, ⟨257, true, (737/2500)⟩, ⟨89, true, (56741/100000)⟩, ⟨49, true, (400189/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨158, true, (439769/1000000)⟩, ⟨489, true, (77871/500000)⟩, ⟨148, true, (321569/1000000)⟩, ⟨125, true, (264341/500000)⟩, ⟨149, true, (1263/5000)⟩, ⟨47, true, (138137/500000)⟩, ⟨389, true, (108977/500000)⟩, ⟨138, true, (325657/1000000)⟩, ⟨238, true, (140921/1000000)⟩, ⟨15, true, (103127/250000)⟩, ⟨58, true, (229/400)⟩, ⟨27, true, (25917/200000)⟩, ⟨59, true, (95493/500000)⟩, ⟨179, true, (2037/20000)⟩, ⟨17, true, (4801/40000)⟩, ⟨368, false, (157307/1000000)⟩, ⟨168, false, (356659/1000000)⟩, ⟨126, true, (36529/125000)⟩, ⟨236, true, (61871/500000)⟩, ⟨26, true, (68243/500000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨157, true, (59629/500000)⟩, ⟨245, true, (39763/125000)⟩, ⟨29, true, (242039/1000000)⟩, ⟨156, true, (233919/500000)⟩, ⟨146, true, (488503/1000000)⟩, ⟨134, true, (309119/500000)⟩, ⟨258, true, (28851/50000)⟩, ⟨124, true, (637329/1000000)⟩, ⟨37, true, (354161/1000000)⟩, ⟨13, true, (80407/200000)⟩, ⟨28, true, (307853/1000000)⟩, ⟨467, false, (90541/250000)⟩, ⟨279, false, (112607/500000)⟩, ⟨57, false, (232461/1000000)⟩, ⟨579, true, (13107/125000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨356, false, (314433/1000000)⟩, ⟨378, true, (123963/500000)⟩, ⟨347, true, (216119/500000)⟩, ⟨456, true, (26631/125000)⟩, ⟨248, true, (401747/1000000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨46, false, (84357/250000)⟩, ⟨468, false, (250577/1000000)⟩, ⟨139, false, (921273200173/1375000000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨14, false, (628837/1000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨34, false, (170659710437/250000000000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨349, true, (843457513761/2750000000000)⟩, ⟨345, true, (44391/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (1199820615981/2750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 32, 34, 37, 38, 39, 40, 41, 44, 46, 49, 50, 51, 53, 54, 57, 58, 59, 60, 62, 63, 65, 66, 68, 69, 70, 71, 74, 75, 76, 78, 79, 80, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 133, [39, 31, 5, 8, 29, 41, 51], ⟨278, true, (57549/125000)⟩⟩, ⟨.polynomial 134, [27, 64, 26, 9, 60, 42, 47], ⟨346, true, (225817/1000000)⟩⟩, ⟨.polynomial 135, [62, 65, 26, 10, 61, 29, 48], ⟨356, true, (250921/1000000)⟩⟩, ⟨.polynomial 42, [38, 33, 69, 63, 15, 61, 48], ⟨57, true, (91209/500000)⟩⟩, ⟨.polynomial 42, [39, 34, 70, 64, 16, 62, 38], ⟨139, true, (26289/50000)⟩⟩, ⟨.polynomial 43, [70, 12, 68, 31, 46, 64, 53], ⟨468, true, (121273/500000)⟩⟩, ⟨.polynomial 43, [71, 13, 69, 32, 47, 65, 50], ⟨123, true, (249713/500000)⟩⟩, ⟨.polynomial 43, [51, 55, 72, 14, 48, 66, 70], ⟨134, false, (662789/1000000)⟩⟩]
def state26 : List Endpoint := [⟨134, false, (662789/1000000)⟩, ⟨123, true, (249713/500000)⟩, ⟨468, true, (121273/500000)⟩, ⟨139, true, (26289/50000)⟩, ⟨57, true, (91209/500000)⟩, ⟨356, true, (250921/1000000)⟩, ⟨346, true, (225817/1000000)⟩, ⟨278, true, (57549/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 136, [49, 3, 9, 1, 72, 15, 0], ⟨289, true, (325213/500000)⟩⟩, ⟨.polynomial 137, [49, 16, 3, 69, 64, 68, 1], ⟨568, true, (181449/500000)⟩⟩, ⟨.polynomial 137, [46, 2, 50, 17, 65, 69, 4], ⟨135, false, (753819/1000000)⟩⟩, ⟨.polynomial 138, [20, 31, 11, 79, 21, 70, 48], ⟨18, true, (455617/1000000)⟩⟩, ⟨.polynomial 139, [47, 80, 78, 9, 24, 69, 46], ⟨369, true, (218741/1000000)⟩⟩, ⟨.polynomial 140, [78, 51, 76, 52, 54, 70, 57], ⟨237, true, (50193/125000)⟩⟩, ⟨.polynomial 141, [79, 20, 77, 75, 55, 1, 58], ⟨239, true, (54543/100000)⟩⟩, ⟨.polynomial 142, [74, 37, 32, 77, 33, 71, 63], ⟨456, true, (214289/1000000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (214289/1000000)⟩, ⟨239, true, (54543/100000)⟩, ⟨237, true, (50193/125000)⟩, ⟨369, true, (218741/1000000)⟩, ⟨18, true, (455617/1000000)⟩, ⟨135, false, (753819/1000000)⟩, ⟨568, true, (181449/500000)⟩, ⟨289, true, (325213/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 143, [27, 20, 82, 44, 39, 70, 65], ⟨279, true, (36421/200000)⟩⟩, ⟨.polynomial 143, [28, 21, 83, 45, 40, 71, 50], ⟨14, true, (508469/1000000)⟩⟩, ⟨.polynomial 144, [4, 22, 1, 44, 3, 72, 65], ⟨379, true, (86527/250000)⟩⟩, ⟨.polynomial 145, [18, 23, 10, 73, 2, 21, 66], ⟨789, true, (153839/500000)⟩⟩, ⟨.polynomial 146, [89, 14, 8, 85, 51, 45, 63], ⟨128, true, (63811/100000)⟩⟩, ⟨.polynomial 146, [90, 15, 9, 86, 52, 46, 67], ⟨46, true, (148511/500000)⟩⟩, ⟨.polynomial 147, [43, 0, 36, 6, 18, 47, 54], ⟨15, true, (207439/500000)⟩⟩, ⟨.polynomial 148, [62, 76, 4, 79, 84, 44, 12], ⟨479, true, (209791/1000000)⟩⟩]
def state28 : List Endpoint := [⟨479, true, (209791/1000000)⟩, ⟨15, true, (207439/500000)⟩, ⟨46, true, (148511/500000)⟩, ⟨128, true, (63811/100000)⟩, ⟨789, true, (153839/500000)⟩, ⟨379, true, (86527/250000)⟩, ⟨14, true, (508469/1000000)⟩, ⟨279, true, (36421/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨479, true, (209791/1000000)⟩, ⟨15, true, (207439/500000)⟩, ⟨46, true, (148511/500000)⟩, ⟨128, true, (63811/100000)⟩, ⟨789, true, (153839/500000)⟩, ⟨379, true, (86527/250000)⟩, ⟨14, true, (508469/1000000)⟩, ⟨568, true, (181449/500000)⟩, ⟨134, false, (662789/1000000)⟩, ⟨123, true, (249713/500000)⟩, ⟨468, true, (121273/500000)⟩, ⟨346, true, (225817/1000000)⟩, ⟨125, true, (264341/500000)⟩, ⟨179, true, (2037/20000)⟩, ⟨368, false, (157307/1000000)⟩, ⟨168, false, (356659/1000000)⟩, ⟨126, true, (36529/125000)⟩, ⟨236, true, (61871/500000)⟩, ⟨26, true, (68243/500000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨245, true, (39763/125000)⟩, ⟨124, true, (637329/1000000)⟩, ⟨13, true, (80407/200000)⟩, ⟨28, true, (307853/1000000)⟩, ⟨279, false, (112607/500000)⟩, ⟨568, false, (393587/1000000)⟩, ⟨24, false, (404179/1000000)⟩, ⟨128, false, (181229027233/250000000000)⟩, ⟨124, false, (764903/1000000)⟩, ⟨123, false, (32247545577/62500000000)⟩, ⟨35, false, (205609/250000)⟩, ⟨12, false, (90393432239/500000000000)⟩, ⟨145, true, (235097/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (334979/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 14, 16, 17, 18, 22, 27, 37, 39, 40, 41, 42, 43, 44, 46, 52, 54, 55, 57, 60, 66, 70, 71, 72, 74, 76, 80, 83, 84, 87, 89, 90, 91, 92, 93] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 149, [9, 38, 22, 35, 31, 14, 15], ⟨23, true, (155321/1000000)⟩⟩, ⟨.polynomial 48, [22, 39, 7, 36, 41, 11, 16], ⟨24, true, (72403/200000)⟩⟩, ⟨.polynomial 48, [23, 40, 8, 37, 42, 12, 28], ⟨168, true, (79863/250000)⟩⟩, ⟨.polynomial 150, [33, 18, 37, 41, 4, 22, 10], ⟨13, false, (250237/500000)⟩⟩, ⟨.polynomial 151, [24, 1, 36, 39, 16, 14, 29], ⟨124, true, (127907/200000)⟩⟩, ⟨.polynomial 152, [1, 29, 4, 18, 14, 42, 10], ⟨12, false, (72879/500000)⟩⟩, ⟨.polynomial 49, [4, 19, 1, 43, 46, 6, 30], ⟨14, true, (514437/1000000)⟩⟩, ⟨.polynomial 153, [47, 11, 10, 44, 30, 20, 31], ⟨18, true, (33111/62500)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (33111/62500)⟩, ⟨14, true, (514437/1000000)⟩, ⟨12, false, (72879/500000)⟩, ⟨124, true, (127907/200000)⟩, ⟨13, false, (250237/500000)⟩, ⟨168, true, (79863/250000)⟩, ⟨24, true, (72403/200000)⟩, ⟨23, true, (155321/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 154, [6, 2, 36], ⟨14, false, (274323/500000)⟩⟩, ⟨.polynomial 154, [7, 3, 2], ⟨124, true, (365347/500000)⟩⟩, ⟨.polynomial 155, [4, 2, 37], ⟨28, false, (340899/1000000)⟩⟩, ⟨.polynomial 156, [7, 4, 19], ⟨34, false, (324413/500000)⟩⟩, ⟨.polynomial 157, [41, 29, 45], ⟨126, false, (299219/1000000)⟩⟩, ⟨.polynomial 158, [3, 49, 0], ⟨146, true, (20979/40000)⟩⟩, ⟨.polynomial 65, [30, 41, 49], ⟨168, false, (67937/200000)⟩⟩, ⟨.polynomial 69, [1, 25, 0], ⟨148, true, (53417/125000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (53417/125000)⟩, ⟨168, false, (67937/200000)⟩, ⟨146, true, (20979/40000)⟩, ⟨126, false, (299219/1000000)⟩, ⟨34, false, (324413/500000)⟩, ⟨28, false, (340899/1000000)⟩, ⟨124, true, (365347/500000)⟩, ⟨14, false, (274323/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨148, true, (53417/125000)⟩, ⟨34, false, (324413/500000)⟩, ⟨28, false, (340899/1000000)⟩, ⟨124, true, (365347/500000)⟩, ⟨14, false, (274323/500000)⟩, ⟨14, true, (514437/1000000)⟩, ⟨46, true, (148511/500000)⟩, ⟨134, false, (662789/1000000)⟩, ⟨346, true, (225817/1000000)⟩, ⟨26, true, (68243/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 4, 5, 6, 7, 9, 18, 24, 27, 34, 51, 54, 55] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [2, 10, 11, 9, 5, 3, 0], ⟨146, true, (16683/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, true⟩, [2, 9, 7, 13, 5, 8], ⟨146, false, (264031/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, false, (264031/500000)⟩, ⟨146, true, (16683/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 1) (u := 0) (low := (16683/31250)) (high := (264031/500000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmpmm
