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

/-! The scalar contradiction of the BC/SH route Rpmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmmm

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

def facts : List SFact := [Bracket.fact (6,5,3) false, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb21 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,0) false) :: tb16
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,8) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (84998592428491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-84998592428491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2611937041581/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2611937041581/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppm.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,3,4,1,6⟩
def clause : Clause := [[(-1,[349, 169]), (1,[139, 469]), (-1,[369, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 0 1 7 9
def clause : Clause := [[(-1,[17, 469]), (-1,[179, 46]), (-1,[79, 146]), (1,[19, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.quad (0,8,9,1) [6, 7] false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (9,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 2 4 6 9
def clause : Clause := [[(-1,[246, 89]), (-1,[469, 28]), (1,[269, 48]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,9,1) [6, 7] false (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 59, 56], ⟨346, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [73, 42, 71, 44, 21], ⟨356, true, (149273/1000000)⟩⟩, ⟨.polynomial 2, [48, 40, 47, 43, 1], ⟨138, true, (104071/1000000)⟩⟩, ⟨.polynomial 3, [50, 30, 46, 36, 6], ⟨359, true, (13497/125000)⟩⟩, ⟨.polynomial 4, [67, 31, 66, 32, 20], ⟨189, true, (28669/200000)⟩⟩, ⟨.polynomial 5, [62, 32, 55, 40, 14], ⟨149, true, (94441/1000000)⟩⟩, ⟨.polynomial 6, [61, 34, 57, 40, 14], ⟨148, true, (11449/100000)⟩⟩, ⟨.polynomial 7, [51, 31, 44, 1, 11], ⟨469, true, (99429/1000000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (99429/1000000)⟩, ⟨148, true, (11449/100000)⟩, ⟨149, true, (94441/1000000)⟩, ⟨189, true, (28669/200000)⟩, ⟨359, true, (13497/125000)⟩, ⟨138, true, (104071/1000000)⟩, ⟨356, true, (149273/1000000)⟩, ⟨346, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 68, 2, 82, 62, 72, 15], ⟨47, true, (128919/1000000)⟩⟩, ⟨.polynomial 9, [52, 69, 36, 78, 5, 73, 13], ⟨57, true, (30887/250000)⟩⟩, ⟨.polynomial 10, [67, 71, 42, 83, 66, 73, 27], ⟨126, true, (127571/1000000)⟩⟩, ⟨.polynomial 11, [57, 72, 43, 79, 52, 77, 26], ⟨346, true, (122941/1000000)⟩⟩, ⟨.polynomial 12, [83, 68, 53, 90, 82, 69, 25], ⟨16, true, (128873/1000000)⟩⟩, ⟨.polynomial 13, [54, 68, 51, 70, 10, 69, 26], ⟨168, true, (120897/1000000)⟩⟩, ⟨.polynomial 14, [61, 89, 81, 73, 86, 70, 36], ⟨256, true, (46529/500000)⟩⟩, ⟨.polynomial 15, [93, 56, 71, 86, 90, 61, 26], ⟨46, true, (123591/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (123591/1000000)⟩, ⟨256, true, (46529/500000)⟩, ⟨168, true, (120897/1000000)⟩, ⟨16, true, (128873/1000000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨126, true, (127571/1000000)⟩, ⟨57, true, (30887/250000)⟩, ⟨47, true, (128919/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [93, 57, 1, 87, 91, 59, 27], ⟨56, true, (138447/1000000)⟩⟩, ⟨.polynomial 17, [1, 14, 78, 63, 83, 58, 37], ⟨468, true, (120439/1000000)⟩⟩, ⟨.polynomial 18, [1, 15, 79, 61, 83, 59, 38], ⟨568, true, (67891/500000)⟩⟩, ⟨.polynomial 19, [83, 11, 42, 3, 79, 51, 33], ⟨467, true, (107723/1000000)⟩⟩, ⟨.polynomial 20, [92, 43, 63, 80, 91, 46, 36], ⟨379, true, (188587/1000000)⟩⟩, ⟨.polynomial 21, [91, 5, 9], ⟨34, true, (84883/250000)⟩⟩, ⟨.polynomial 22, [92, 9, 63], ⟨13, true, (314873/1000000)⟩⟩, ⟨.polynomial 23, [14, 87, 54], ⟨14, true, (314919/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (314919/1000000)⟩, ⟨13, true, (314873/1000000)⟩, ⟨34, true, (84883/250000)⟩, ⟨379, true, (188587/1000000)⟩, ⟨467, true, (107723/1000000)⟩, ⟨568, true, (67891/500000)⟩, ⟨468, true, (120439/1000000)⟩, ⟨56, true, (138447/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 85, 6], ⟨48, true, (33703/100000)⟩⟩, ⟨.polynomial 25, [15, 89, 54], ⟨15, true, (77387/250000)⟩⟩, ⟨.polynomial 26, [9, 87, 7], ⟨58, true, (367229/1000000)⟩⟩, ⟨.polynomial 27, [86, 16, 68], ⟨123, true, (313571/1000000)⟩⟩, ⟨.polynomial 28, [84, 77, 10], ⟨248, true, (306439/1000000)⟩⟩, ⟨.polynomial 29, [69, 8, 52], ⟨139, true, (374587/1000000)⟩⟩, ⟨.polynomial 30, [61, 10, 55], ⟨146, true, (293723/1000000)⟩⟩, ⟨.polynomial 31, [45], ⟨89, true, (310593/1000000)⟩⟩]
def state3 : List Endpoint := [⟨89, true, (310593/1000000)⟩, ⟨146, true, (293723/1000000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨248, true, (306439/1000000)⟩, ⟨123, true, (313571/1000000)⟩, ⟨58, true, (367229/1000000)⟩, ⟨15, true, (77387/250000)⟩, ⟨48, true, (33703/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [94, 32], ⟨16, true, (16533/125000)⟩⟩, ⟨.polynomial 33, [57, 47], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 34, [3, 34], ⟨469, true, (34811/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 33, 18, 105, 10, 80, 69], ⟨468, true, (134559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [57, 34, 19, 106, 96, 15, 62], ⟨679, true, (54049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [57, 78, 4, 107, 10, 79, 65], ⟨568, true, (76607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [58, 79, 5, 108, 6, 74, 33], ⟨689, true, (26151/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [56, 3, 100, 23, 57, 41], ⟨146, false, (659989/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨689, true, (26151/200000)⟩, ⟨568, true, (76607/500000)⟩, ⟨679, true, (54049/500000)⟩, ⟨468, true, (134559/1000000)⟩, ⟨469, true, (34811/250000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, false, (659989/1000000)⟩, ⟨689, true, (26151/200000)⟩, ⟨568, true, (76607/500000)⟩, ⟨679, true, (54049/500000)⟩, ⟨469, true, (34811/250000)⟩, ⟨69, true, (80399/500000)⟩, ⟨16, true, (16533/125000)⟩, ⟨146, true, (293723/1000000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨248, true, (306439/1000000)⟩, ⟨123, true, (313571/1000000)⟩, ⟨15, true, (77387/250000)⟩, ⟨48, true, (33703/100000)⟩, ⟨14, true, (314919/1000000)⟩, ⟨13, true, (314873/1000000)⟩, ⟨34, true, (84883/250000)⟩, ⟨46, true, (123591/1000000)⟩, ⟨168, true, (120897/1000000)⟩, ⟨346, true, (122941/1000000)⟩, ⟨126, true, (127571/1000000)⟩, ⟨47, true, (128919/1000000)⟩, ⟨148, true, (11449/100000)⟩, ⟨359, true, (13497/125000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (84998592428491/251000000000000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 24, 26, 28, 29, 31, 33, 36, 40, 41, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 63, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [33, 17, 69, 6, 83, 10, 67], ⟨236, true, (60121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [34, 18, 70, 7, 35, 25], ⟨156, false, (139513/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [34, 41, 70, 73, 39, 38], ⟨37, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [35, 42, 71, 74, 84, 66, 65], ⟨257, true, (163019/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [36, 43, 72, 75, 83, 23, 64], ⟨267, true, (50209/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [37, 44, 73, 76, 20, 63, 61], ⟨347, true, (289117/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [38, 45, 74, 77, 82, 61, 28], ⟨357, true, (5779/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [39, 46, 75, 78, 79, 55, 53], ⟨457, true, (14607/125000)⟩⟩]
def state5 : List Endpoint := [⟨457, true, (14607/125000)⟩, ⟨357, true, (5779/20000)⟩, ⟨347, true, (289117/1000000)⟩, ⟨267, true, (50209/500000)⟩, ⟨257, true, (163019/1000000)⟩, ⟨37, false, (124149/200000)⟩, ⟨156, false, (139513/200000)⟩, ⟨236, true, (60121/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [40, 47, 76, 79, 24, 15, 12], ⟨467, true, (2554/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [41, 48, 77, 80, 21, 30, 53], ⟨478, true, (5999/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 28, 75, 9, 91, 86, 82], ⟨56, true, (111917/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 29, 76, 10, 91, 25, 24], ⟨16, true, (32939/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 30, 77, 11, 90, 86, 32], ⟨67, true, (125753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,5, true⟩, [44, 31, 78, 12, 43, 72], ⟨356, false, (243599/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 32, 79, 13, 10, 7, 6], ⟨567, true, (29941/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [43, 66, 10, 14, 24, 72, 5], ⟨468, true, (69129/500000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (69129/500000)⟩, ⟨567, true, (29941/200000)⟩, ⟨356, false, (243599/500000)⟩, ⟨67, true, (125753/1000000)⟩, ⟨16, true, (32939/200000)⟩, ⟨56, true, (111917/500000)⟩, ⟨478, true, (5999/40000)⟩, ⟨467, true, (2554/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 61, 68, 10, 38, 62, 57], ⟨579, true, (94589/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [15, 57, 2, 60, 98, 97, 96], ⟨27, true, (51877/500000)⟩⟩, ⟨.polynomial 35, [93, 6, 71], ⟨13, true, (70139/200000)⟩⟩, ⟨.polynomial 36, [94, 6, 70], ⟨37, true, (311753/1000000)⟩⟩, ⟨.polynomial 37, [36, 89, 4], ⟨48, true, (354849/1000000)⟩⟩, ⟨.polynomial 38, [10, 90, 23], ⟨58, true, (14689/31250)⟩⟩, ⟨.polynomial 39, [10, 91, 39], ⟨18, true, (11831/31250)⟩⟩, ⟨.polynomial 40, [92, 28, 24], ⟨89, true, (384553/1000000)⟩⟩]
def state7 : List Endpoint := [⟨89, true, (384553/1000000)⟩, ⟨18, true, (11831/31250)⟩, ⟨58, true, (14689/31250)⟩, ⟨48, true, (354849/1000000)⟩, ⟨37, true, (311753/1000000)⟩, ⟨13, true, (70139/200000)⟩, ⟨27, true, (51877/500000)⟩, ⟨579, true, (94589/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨89, true, (384553/1000000)⟩, ⟨18, true, (11831/31250)⟩, ⟨58, true, (14689/31250)⟩, ⟨48, true, (354849/1000000)⟩, ⟨37, true, (311753/1000000)⟩, ⟨13, true, (70139/200000)⟩, ⟨27, true, (51877/500000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨468, true, (69129/500000)⟩, ⟨567, true, (29941/200000)⟩, ⟨356, false, (243599/500000)⟩, ⟨67, true, (125753/1000000)⟩, ⟨16, true, (32939/200000)⟩, ⟨56, true, (111917/500000)⟩, ⟨467, true, (2554/15625)⟩, ⟨347, true, (289117/1000000)⟩, ⟨37, false, (124149/200000)⟩, ⟨236, true, (60121/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨679, true, (54049/500000)⟩, ⟨69, true, (80399/500000)⟩, ⟨139, true, (374587/1000000)⟩, ⟨15, true, (77387/250000)⟩, ⟨359, true, (13497/125000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 21, 23, 24, 27, 29, 32, 35, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 103, 104, 105, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [58, 56, 8], ⟨248, true, (162129/500000)⟩⟩, ⟨.polynomial 42, [16, 50, 43], ⟨134, true, (475117/1000000)⟩⟩, ⟨.polynomial 43, [44, 16, 40], ⟨146, true, (21841/62500)⟩⟩, ⟨.polynomial 44, [44, 12, 41], ⟨156, true, (67141/200000)⟩⟩, ⟨.polynomial 45, [42, 41, 23], ⟨169, true, (147049/500000)⟩⟩, ⟨.polynomial 46, [57, 52, 56, 55, 15], ⟨138, true, (5943/50000)⟩⟩, ⟨.polynomial 47, [73, 45, 28, 29, 33], ⟨59, true, (94333/1000000)⟩⟩, ⟨.polynomial 48, [5, 46, 28, 52, 34], ⟨149, true, (51597/500000)⟩⟩]
def state8 : List Endpoint := [⟨149, true, (51597/500000)⟩, ⟨59, true, (94333/1000000)⟩, ⟨138, true, (5943/50000)⟩, ⟨169, true, (147049/500000)⟩, ⟨156, true, (67141/200000)⟩, ⟨146, true, (21841/62500)⟩, ⟨134, true, (475117/1000000)⟩, ⟨248, true, (162129/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [6, 69, 0, 12, 61, 72, 34], ⟨47, true, (69781/500000)⟩⟩, ⟨.polynomial 10, [68, 71, 6, 77, 67, 10, 43], ⟨126, true, (148573/1000000)⟩⟩, ⟨.polynomial 11, [8, 72, 7, 75, 60, 13, 42], ⟨346, true, (145667/1000000)⟩⟩, ⟨.polynomial 50, [63, 73, 7, 76, 61, 13, 43], ⟨356, true, (32987/200000)⟩⟩, ⟨.polynomial 51, [62, 12, 7, 77, 33, 74, 44], ⟨369, true, (130083/1000000)⟩⟩, ⟨.polynomial 13, [63, 12, 60, 72, 7, 71, 43], ⟨168, true, (64679/500000)⟩⟩, ⟨.polynomial 15, [86, 64, 72, 19, 83, 12, 43], ⟨46, true, (69503/500000)⟩⟩, ⟨.polynomial 17, [0, 9, 77, 13, 18, 65, 50], ⟨468, true, (28397/200000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (28397/200000)⟩, ⟨46, true, (69503/500000)⟩, ⟨168, true, (64679/500000)⟩, ⟨369, true, (130083/1000000)⟩, ⟨356, true, (32987/200000)⟩, ⟨346, true, (145667/1000000)⟩, ⟨126, true, (148573/1000000)⟩, ⟨47, true, (69781/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [29, 10, 78, 68, 18, 66, 51], ⟨568, true, (90591/500000)⟩⟩, ⟨.polynomial 52, [79, 38, 17, 67, 37, 11, 52], ⟨689, true, (13593/100000)⟩⟩, ⟨.polynomial 20, [85, 55, 70, 79, 23, 25, 51], ⟨379, true, (99767/500000)⟩⟩, ⟨.polynomial 53, [59, 80, 20, 26, 21, 56, 52], ⟨789, true, (155171/1000000)⟩⟩, ⟨.polynomial 21, [86, 5, 9], ⟨34, true, (377673/1000000)⟩⟩, ⟨.polynomial 23, [12, 85, 63], ⟨14, true, (162781/500000)⟩⟩, ⟨.polynomial 24, [7, 84, 6], ⟨48, true, (373991/1000000)⟩⟩, ⟨.polynomial 26, [36, 85, 6], ⟨58, true, (15563/31250)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (15563/31250)⟩, ⟨48, true, (373991/1000000)⟩, ⟨14, true, (162781/500000)⟩, ⟨34, true, (377673/1000000)⟩, ⟨789, true, (155171/1000000)⟩, ⟨379, true, (99767/500000)⟩, ⟨689, true, (13593/100000)⟩, ⟨568, true, (90591/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [86, 44, 6], ⟨89, true, (12179/31250)⟩⟩, ⟨.polynomial 27, [42, 15, 75], ⟨123, true, (72363/200000)⟩⟩, ⟨.polynomial 29, [75, 7, 63], ⟨139, true, (192767/500000)⟩⟩, ⟨.polynomial 33, [22, 58], ⟨69, true, (169499/1000000)⟩⟩, ⟨.polynomial 34, [25, 52], ⟨469, true, (33133/200000)⟩⟩, ⟨.polynomial 55, [27], ⟨145, false, (524883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 18, 43, 96, 7, 84, 74], ⟨468, true, (1167/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [67, 19, 44, 97, 92, 12, 38], ⟨679, true, (60187/500000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (60187/500000)⟩, ⟨468, true, (1167/8000)⟩, ⟨145, false, (524883/1000000)⟩, ⟨469, true, (33133/200000)⟩, ⟨69, true, (169499/1000000)⟩, ⟨139, true, (192767/500000)⟩, ⟨123, true, (72363/200000)⟩, ⟨89, true, (12179/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [48, 80, 43, 98, 25, 55, 39], ⟨569, true, (19427/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [49, 81, 44, 99, 8, 79, 13], ⟨689, true, (14677/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 20, 96, 46, 107, 8, 94], ⟨236, true, (631/5000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [67, 21, 97, 47, 68, 60], ⟨156, false, (43481/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [67, 73, 97, 100, 15, 34, 89], ⟨347, true, (30539/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [68, 74, 98, 101, 22, 34, 8], ⟨467, true, (47471/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [69, 75, 99, 102, 51, 34, 5], ⟨567, true, (87757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 28, 97, 4, 109, 44, 17], ⟨16, true, (173781/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (173781/1000000)⟩, ⟨567, true, (87757/500000)⟩, ⟨467, true, (47471/250000)⟩, ⟨347, true, (30539/100000)⟩, ⟨156, false, (43481/62500)⟩, ⟨236, true, (631/5000)⟩, ⟨689, true, (14677/100000)⟩, ⟨569, true, (19427/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨16, true, (173781/1000000)⟩, ⟨567, true, (87757/500000)⟩, ⟨467, true, (47471/250000)⟩, ⟨347, true, (30539/100000)⟩, ⟨156, false, (43481/62500)⟩, ⟨236, true, (631/5000)⟩, ⟨689, true, (14677/100000)⟩, ⟨679, true, (60187/500000)⟩, ⟨468, true, (1167/8000)⟩, ⟨145, false, (524883/1000000)⟩, ⟨69, true, (169499/1000000)⟩, ⟨139, true, (192767/500000)⟩, ⟨58, true, (15563/31250)⟩, ⟨46, true, (69503/500000)⟩, ⟨168, true, (64679/500000)⟩, ⟨369, true, (130083/1000000)⟩, ⟨346, true, (145667/1000000)⟩, ⟨47, true, (69781/500000)⟩, ⟨37, true, (311753/1000000)⟩, ⟨27, true, (51877/500000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 25, 26, 27, 29, 31, 44, 46, 47, 53, 56, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [30, 16, 57, 5, 19, 18, 17], ⟨67, true, (13991/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [31, 17, 58, 6, 31], ⟨346, false, (44079/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [6, 40, 3, 43, 72, 71, 70], ⟨27, true, (103783/1000000)⟩⟩, ⟨.polynomial 35, [68, 3, 53], ⟨13, true, (359781/1000000)⟩⟩, ⟨.polynomial 36, [69, 3, 52], ⟨37, true, (32591/100000)⟩⟩, ⟨.polynomial 56, [70, 15, 20], ⟨39, true, (196291/500000)⟩⟩, ⟨.polynomial 37, [19, 67, 14], ⟨48, true, (377881/1000000)⟩⟩, ⟨.polynomial 39, [7, 68, 21], ⟨18, true, (396139/1000000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (396139/1000000)⟩, ⟨48, true, (377881/1000000)⟩, ⟨39, true, (196291/500000)⟩, ⟨37, true, (32591/100000)⟩, ⟨13, true, (359781/1000000)⟩, ⟨27, true, (103783/1000000)⟩, ⟨346, false, (44079/100000)⟩, ⟨67, true, (13991/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [69, 18, 14], ⟨89, true, (409269/1000000)⟩⟩, ⟨.polynomial 41, [66, 64, 17], ⟨248, true, (531/1600)⟩⟩, ⟨.polynomial 42, [13, 59, 52], ⟨134, true, (49139/100000)⟩⟩, ⟨.polynomial 43, [53, 13, 49], ⟨146, true, (93971/250000)⟩⟩, ⟨.polynomial 44, [53, 13, 50], ⟨156, true, (180757/500000)⟩⟩, ⟨.polynomial 45, [51, 50, 20], ⟨169, true, (153187/500000)⟩⟩, ⟨.polynomial 2, [3, 61, 67, 64, 12], ⟨138, true, (123297/1000000)⟩⟩, ⟨.polynomial 3, [69, 54, 66, 58, 24], ⟨359, true, (115731/1000000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (115731/1000000)⟩, ⟨138, true, (123297/1000000)⟩, ⟨169, true, (153187/500000)⟩, ⟨156, true, (180757/500000)⟩, ⟨146, true, (93971/250000)⟩, ⟨134, true, (49139/100000)⟩, ⟨248, true, (531/1600)⟩, ⟨89, true, (409269/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 48, [5, 55, 27, 61, 43], ⟨149, true, (106463/1000000)⟩⟩, ⟨.polynomial 57, [11, 56, 79, 1, 43], ⟨59, true, (24927/250000)⟩⟩, ⟨.polynomial 49, [7, 78, 1, 13, 70, 81, 44], ⟨47, true, (18177/125000)⟩⟩, ⟨.polynomial 10, [77, 80, 7, 86, 76, 11, 53], ⟨126, true, (38501/250000)⟩⟩, ⟨.polynomial 11, [9, 81, 8, 84, 70, 13, 52], ⟨346, true, (76893/500000)⟩⟩, ⟨.polynomial 50, [72, 82, 8, 85, 71, 33, 53], ⟨356, true, (171577/1000000)⟩⟩, ⟨.polynomial 51, [72, 13, 8, 86, 33, 83, 54], ⟨369, true, (34001/250000)⟩⟩, ⟨.polynomial 13, [73, 13, 70, 81, 8, 80, 53], ⟨168, true, (131057/1000000)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (131057/1000000)⟩, ⟨369, true, (34001/250000)⟩, ⟨356, true, (171577/1000000)⟩, ⟨346, true, (76893/500000)⟩, ⟨126, true, (38501/250000)⟩, ⟨47, true, (18177/125000)⟩, ⟨59, true, (24927/250000)⟩, ⟨149, true, (106463/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 15, [95, 74, 81, 20, 92, 13, 53], ⟨46, true, (142579/1000000)⟩⟩, ⟨.polynomial 17, [0, 10, 86, 14, 18, 75, 60], ⟨468, true, (74563/500000)⟩⟩, ⟨.polynomial 18, [47, 11, 87, 77, 38, 76, 61], ⟨568, true, (46657/250000)⟩⟩, ⟨.polynomial 20, [93, 64, 78, 87, 23, 47, 60], ⟨379, true, (50209/250000)⟩⟩, ⟨.polynomial 53, [68, 88, 20, 48, 40, 65, 61], ⟨789, true, (161627/1000000)⟩⟩, ⟨.polynomial 21, [94, 4, 8], ⟨34, true, (77873/200000)⟩⟩, ⟨.polynomial 23, [11, 93, 72], ⟨14, true, (41427/125000)⟩⟩, ⟨.polynomial 24, [6, 92, 5], ⟨48, true, (76941/200000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (76941/200000)⟩, ⟨14, true, (41427/125000)⟩, ⟨34, true, (77873/200000)⟩, ⟨789, true, (161627/1000000)⟩, ⟨379, true, (50209/250000)⟩, ⟨568, true, (46657/250000)⟩, ⟨468, true, (74563/500000)⟩, ⟨46, true, (142579/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [53, 93, 5], ⟨58, true, (251731/500000)⟩⟩, ⟨.polynomial 27, [38, 13, 83], ⟨123, true, (93301/250000)⟩⟩, ⟨.polynomial 29, [83, 6, 71], ⟨139, true, (96709/250000)⟩⟩, ⟨.polynomial 33, [21, 66], ⟨69, true, (88287/500000)⟩⟩, ⟨.polynomial 34, [24, 60], ⟨469, true, (89097/500000)⟩⟩, ⟨.polynomial 58, [23, 60], ⟨149, true, (27179/250000)⟩⟩, ⟨.polynomial 55, [27], ⟨145, false, (50861/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 17, 60, 104, 7, 92, 83], ⟨468, true, (75051/500000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (75051/500000)⟩, ⟨145, false, (50861/100000)⟩, ⟨149, true, (27179/250000)⟩, ⟨469, true, (89097/500000)⟩, ⟨69, true, (88287/500000)⟩, ⟨139, true, (96709/250000)⟩, ⟨123, true, (93301/250000)⟩, ⟨58, true, (251731/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (75051/500000)⟩, ⟨145, false, (50861/100000)⟩, ⟨149, true, (27179/250000)⟩, ⟨469, true, (89097/500000)⟩, ⟨69, true, (88287/500000)⟩, ⟨139, true, (96709/250000)⟩, ⟨123, true, (93301/250000)⟩, ⟨58, true, (251731/500000)⟩, ⟨14, true, (41427/125000)⟩, ⟨34, true, (77873/200000)⟩, ⟨789, true, (161627/1000000)⟩, ⟨379, true, (50209/250000)⟩, ⟨46, true, (142579/1000000)⟩, ⟨168, true, (131057/1000000)⟩, ⟨369, true, (34001/250000)⟩, ⟨356, true, (171577/1000000)⟩, ⟨346, true, (76893/500000)⟩, ⟨47, true, (18177/125000)⟩, ⟨59, true, (24927/250000)⟩, ⟨359, true, (115731/1000000)⟩, ⟨156, true, (180757/500000)⟩, ⟨146, true, (93971/250000)⟩, ⟨134, true, (49139/100000)⟩, ⟨89, true, (409269/1000000)⟩, ⟨37, true, (32591/100000)⟩, ⟨13, true, (359781/1000000)⟩, ⟨27, true, (103783/1000000)⟩, ⟨67, true, (13991/100000)⟩, ⟨16, true, (173781/1000000)⟩, ⟨579, true, (94589/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 24, 27, 28, 29, 31, 35, 36, 37, 39, 40, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [44, 15, 30, 71, 66, 11, 29], ⟨679, true, (120707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [32, 55, 28, 72, 19, 20, 30], ⟨569, true, (100121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [33, 56, 29, 73, 25, 54, 12], ⟨689, true, (30133/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [43, 16, 70, 31, 81, 9, 68], ⟨236, true, (127607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [44, 17, 71, 32, 45, 38], ⟨156, false, (695321/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [44, 50, 71, 74, 14, 27, 63], ⟨347, true, (311391/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [45, 51, 72, 75, 18, 27, 9], ⟨467, true, (200283/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [46, 52, 73, 76, 37, 27, 5], ⟨567, true, (45689/250000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (45689/250000)⟩, ⟨467, true, (200283/1000000)⟩, ⟨347, true, (311391/1000000)⟩, ⟨156, false, (695321/1000000)⟩, ⟨236, true, (127607/1000000)⟩, ⟨689, true, (30133/200000)⟩, ⟨569, true, (100121/1000000)⟩, ⟨679, true, (120707/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 24, 71, 4, 83, 33, 16], ⟨16, true, (176689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [47, 25, 72, 5, 35, 33, 26], ⟨67, true, (35783/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [48, 26, 73, 6, 48], ⟨346, false, (439383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 61, 66, 5, 30, 62, 58], ⟨579, true, (95411/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 58, 4, 61, 88, 87, 86], ⟨27, true, (103789/1000000)⟩⟩, ⟨.polynomial 35, [84, 4, 69], ⟨13, true, (362689/1000000)⟩⟩, ⟨.polynomial 36, [85, 4, 68], ⟨37, true, (82283/250000)⟩⟩, ⟨.polynomial 56, [86, 19, 29], ⟨39, true, (202789/500000)⟩⟩]
def state19 : List Endpoint := [⟨39, true, (202789/500000)⟩, ⟨37, true, (82283/250000)⟩, ⟨13, true, (362689/1000000)⟩, ⟨27, true, (103789/1000000)⟩, ⟨579, true, (95411/1000000)⟩, ⟨346, false, (439383/1000000)⟩, ⟨67, true, (35783/250000)⟩, ⟨16, true, (176689/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [28, 83, 16], ⟨48, true, (385681/1000000)⟩⟩, ⟨.polynomial 39, [8, 84, 30], ⟨18, true, (200373/500000)⟩⟩, ⟨.polynomial 40, [85, 22, 15], ⟨89, true, (420239/1000000)⟩⟩, ⟨.polynomial 41, [82, 80, 19], ⟨248, true, (168051/500000)⟩⟩, ⟨.polynomial 42, [14, 75, 70], ⟨134, true, (497391/1000000)⟩⟩, ⟨.polynomial 43, [71, 14, 67], ⟨146, true, (386283/1000000)⟩⟩, ⟨.polynomial 44, [71, 14, 68], ⟨156, true, (92189/250000)⟩⟩, ⟨.polynomial 45, [69, 68, 22], ⟨169, true, (306707/1000000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (306707/1000000)⟩, ⟨156, true, (92189/250000)⟩, ⟨146, true, (386283/1000000)⟩, ⟨134, true, (497391/1000000)⟩, ⟨248, true, (168051/500000)⟩, ⟨89, true, (420239/1000000)⟩, ⟨18, true, (200373/500000)⟩, ⟨48, true, (385681/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨169, true, (306707/1000000)⟩, ⟨156, true, (92189/250000)⟩, ⟨146, true, (386283/1000000)⟩, ⟨134, true, (497391/1000000)⟩, ⟨248, true, (168051/500000)⟩, ⟨89, true, (420239/1000000)⟩, ⟨18, true, (200373/500000)⟩, ⟨48, true, (385681/1000000)⟩, ⟨39, true, (202789/500000)⟩, ⟨37, true, (82283/250000)⟩, ⟨13, true, (362689/1000000)⟩, ⟨27, true, (103789/1000000)⟩, ⟨579, true, (95411/1000000)⟩, ⟨346, false, (439383/1000000)⟩, ⟨67, true, (35783/250000)⟩, ⟨16, true, (176689/1000000)⟩, ⟨236, true, (127607/1000000)⟩, ⟨145, false, (50861/100000)⟩, ⟨149, true, (27179/250000)⟩, ⟨139, true, (96709/250000)⟩, ⟨58, true, (251731/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 25, 26, 29, 31, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [3, 44, 50, 47, 13], ⟨138, true, (62481/500000)⟩⟩, ⟨.polynomial 3, [52, 39, 49, 43, 18], ⟨359, true, (59717/500000)⟩⟩, ⟨.polynomial 57, [10, 40, 61, 0, 28], ⟨59, true, (102957/1000000)⟩⟩, ⟨.polynomial 49, [6, 60, 21, 12, 52, 63, 29], ⟨47, true, (147797/1000000)⟩⟩, ⟨.polynomial 11, [7, 62, 6, 65, 51, 11, 35], ⟨346, true, (6271/40000)⟩⟩, ⟨.polynomial 50, [53, 63, 6, 66, 52, 25, 36], ⟨356, true, (21643/125000)⟩⟩, ⟨.polynomial 51, [53, 11, 6, 67, 25, 64, 37], ⟨369, true, (3439/25000)⟩⟩, ⟨.polynomial 13, [54, 11, 51, 62, 6, 61, 36], ⟨168, true, (131887/1000000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (131887/1000000)⟩, ⟨369, true, (3439/25000)⟩, ⟨356, true, (21643/125000)⟩, ⟨346, true, (6271/40000)⟩, ⟨47, true, (147797/1000000)⟩, ⟨59, true, (102957/1000000)⟩, ⟨359, true, (59717/500000)⟩, ⟨138, true, (62481/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 15, [76, 55, 62, 18, 73, 11, 36], ⟨46, true, (28767/200000)⟩⟩, ⟨.polynomial 17, [0, 8, 67, 12, 16, 56, 43], ⟨468, true, (37917/250000)⟩⟩, ⟨.polynomial 18, [31, 9, 68, 58, 30, 57, 44], ⟨568, true, (4699/25000)⟩⟩, ⟨.polynomial 20, [74, 47, 59, 68, 21, 23, 43], ⟨379, true, (40341/200000)⟩⟩, ⟨.polynomial 53, [51, 69, 18, 24, 32, 48, 44], ⟨789, true, (81777/500000)⟩⟩, ⟨.polynomial 21, [75, 4, 8], ⟨34, true, (39361/100000)⟩⟩, ⟨.polynomial 23, [10, 74, 55], ⟨14, true, (333797/1000000)⟩⟩, ⟨.polynomial 24, [6, 73, 5], ⟨48, true, (388503/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (388503/1000000)⟩, ⟨14, true, (333797/1000000)⟩, ⟨34, true, (39361/100000)⟩, ⟨789, true, (81777/500000)⟩, ⟨379, true, (40341/200000)⟩, ⟨568, true, (4699/25000)⟩, ⟨468, true, (37917/250000)⟩, ⟨46, true, (28767/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [37, 74, 5], ⟨58, true, (252397/500000)⟩⟩, ⟨.polynomial 59, [33, 71, 12], ⟨234, true, (188691/500000)⟩⟩, ⟨.polynomial 28, [72, 70, 8], ⟨248, true, (84417/250000)⟩⟩, ⟨.polynomial 29, [65, 7, 55], ⟨139, true, (77541/200000)⟩⟩, ⟨.polynomial 33, [20, 50], ⟨69, true, (88383/500000)⟩⟩, ⟨.polynomial 34, [23, 45], ⟨469, true, (45781/250000)⟩⟩, ⟨.polynomial 58, [22, 45], ⟨149, true, (54417/500000)⟩⟩, ⟨.polynomial 55, [26], ⟨145, false, (502609/1000000)⟩⟩]
def state23 : List Endpoint := [⟨145, false, (502609/1000000)⟩, ⟨149, true, (54417/500000)⟩, ⟨469, true, (45781/250000)⟩, ⟨69, true, (88383/500000)⟩, ⟨139, true, (77541/200000)⟩, ⟨248, true, (84417/250000)⟩, ⟨234, true, (188691/500000)⟩, ⟨58, true, (252397/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [59, 18, 45, 86, 81, 12, 36], ⟨679, true, (15127/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [47, 70, 39, 87, 22, 23, 37], ⟨569, true, (319/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [48, 71, 40, 88, 31, 69, 13], ⟨689, true, (152597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [60, 17, 85, 18, 96, 9, 83], ⟨236, true, (128123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [59, 20, 86, 43, 60, 53], ⟨156, false, (347569/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [59, 65, 86, 89, 15, 32, 78], ⟨347, true, (31359/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [60, 66, 87, 90, 21, 32, 8], ⟨467, true, (204289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [61, 67, 88, 91, 52, 32, 5], ⟨567, true, (185429/1000000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (185429/1000000)⟩, ⟨467, true, (204289/1000000)⟩, ⟨347, true, (31359/100000)⟩, ⟨156, false, (347569/500000)⟩, ⟨236, true, (128123/1000000)⟩, ⟨689, true, (152597/1000000)⟩, ⟨569, true, (319/3125)⟩, ⟨679, true, (15127/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 27, 86, 4, 98, 42, 17], ⟨16, true, (177747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 28, 87, 5, 44, 42, 29], ⟨67, true, (28817/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [63, 29, 88, 6, 63], ⟨346, false, (438867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 76, 81, 5, 33, 77, 73], ⟨579, true, (23951/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 73, 4, 76, 103, 102, 101], ⟨27, true, (6487/62500)⟩⟩, ⟨.polynomial 35, [99, 4, 84], ⟨13, true, (363747/1000000)⟩⟩, ⟨.polynomial 36, [100, 4, 83], ⟨37, true, (66017/200000)⟩⟩, ⟨.polynomial 56, [101, 18, 32], ⟨39, true, (203663/500000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (203663/500000)⟩, ⟨37, true, (66017/200000)⟩, ⟨13, true, (363747/1000000)⟩, ⟨27, true, (6487/62500)⟩, ⟨579, true, (23951/250000)⟩, ⟨346, false, (438867/1000000)⟩, ⟨67, true, (28817/200000)⟩, ⟨16, true, (177747/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨39, true, (203663/500000)⟩, ⟨37, true, (66017/200000)⟩, ⟨13, true, (363747/1000000)⟩, ⟨27, true, (6487/62500)⟩, ⟨579, true, (23951/250000)⟩, ⟨346, false, (438867/1000000)⟩, ⟨67, true, (28817/200000)⟩, ⟨16, true, (177747/1000000)⟩, ⟨567, true, (185429/1000000)⟩, ⟨467, true, (204289/1000000)⟩, ⟨347, true, (31359/100000)⟩, ⟨236, true, (128123/1000000)⟩, ⟨689, true, (152597/1000000)⟩, ⟨679, true, (15127/125000)⟩, ⟨145, false, (502609/1000000)⟩, ⟨149, true, (54417/500000)⟩, ⟨69, true, (88383/500000)⟩, ⟨139, true, (77541/200000)⟩, ⟨248, true, (84417/250000)⟩, ⟨58, true, (252397/500000)⟩, ⟨48, true, (388503/1000000)⟩, ⟨168, true, (131887/1000000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 32, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [7, 59, 21], ⟨18, true, (201317/500000)⟩⟩, ⟨.polynomial 40, [60, 17, 13], ⟨89, true, (422363/1000000)⟩⟩, ⟨.polynomial 42, [12, 49, 44], ⟨134, true, (49959/100000)⟩⟩, ⟨.polynomial 43, [45, 12, 41], ⟨146, true, (390289/1000000)⟩⟩, ⟨.polynomial 44, [45, 12, 42], ⟨156, true, (371429/1000000)⟩⟩, ⟨.polynomial 45, [43, 42, 18], ⟨169, true, (38377/125000)⟩⟩, ⟨.polynomial 2, [3, 51, 57, 54, 11], ⟨138, true, (5023/40000)⟩⟩, ⟨.polynomial 3, [59, 46, 56, 50, 21], ⟨359, true, (6043/50000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (6043/50000)⟩, ⟨138, true, (5023/40000)⟩, ⟨169, true, (38377/125000)⟩, ⟨156, true, (371429/1000000)⟩, ⟨146, true, (390289/1000000)⟩, ⟨134, true, (49959/100000)⟩, ⟨89, true, (422363/1000000)⟩, ⟨18, true, (201317/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [8, 47, 68, 0, 35], ⟨59, true, (103769/1000000)⟩⟩, ⟨.polynomial 49, [6, 67, 24, 10, 59, 70, 36], ⟨47, true, (1483/10000)⟩⟩, ⟨.polynomial 11, [7, 69, 6, 72, 58, 30, 42], ⟨346, true, (15789/100000)⟩⟩, ⟨.polynomial 50, [60, 70, 6, 73, 59, 30, 43], ⟨356, true, (173639/1000000)⟩⟩, ⟨.polynomial 51, [60, 10, 6, 74, 29, 71, 44], ⟨369, true, (8623/62500)⟩⟩, ⟨.polynomial 13, [61, 31, 58, 69, 6, 68, 43], ⟨168, true, (66097/500000)⟩⟩, ⟨.polynomial 15, [83, 62, 69, 16, 80, 11, 43], ⟨46, true, (72147/500000)⟩⟩, ⟨.polynomial 17, [0, 8, 74, 12, 35, 63, 50], ⟨468, true, (38149/250000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (38149/250000)⟩, ⟨46, true, (72147/500000)⟩, ⟨168, true, (66097/500000)⟩, ⟨369, true, (8623/62500)⟩, ⟨356, true, (173639/1000000)⟩, ⟨346, true, (15789/100000)⟩, ⟨47, true, (1483/10000)⟩, ⟨59, true, (103769/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 18, [38, 9, 75, 65, 35, 64, 51], ⟨568, true, (47089/250000)⟩⟩, ⟨.polynomial 20, [81, 54, 66, 75, 19, 21, 50], ⟨379, true, (101037/500000)⟩⟩, ⟨.polynomial 53, [58, 76, 17, 22, 37, 55, 51], ⟨789, true, (82127/500000)⟩⟩, ⟨.polynomial 21, [82, 4, 8], ⟨34, true, (24699/62500)⟩⟩, ⟨.polynomial 23, [10, 81, 62], ⟨14, true, (3343/10000)⟩⟩, ⟨.polynomial 24, [6, 80, 5], ⟨48, true, (38989/100000)⟩⟩, ⟨.polynomial 26, [44, 81, 5], ⟨58, true, (50519/100000)⟩⟩, ⟨.polynomial 59, [34, 78, 12], ⟨234, true, (379013/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (379013/1000000)⟩, ⟨58, true, (50519/100000)⟩, ⟨48, true, (38989/100000)⟩, ⟨14, true, (3343/10000)⟩, ⟨34, true, (24699/62500)⟩, ⟨789, true, (82127/500000)⟩, ⟨379, true, (101037/500000)⟩, ⟨568, true, (47089/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [79, 77, 8], ⟨248, true, (84649/250000)⟩⟩, ⟨.polynomial 29, [72, 7, 62], ⟨139, true, (194037/500000)⟩⟩, ⟨.polynomial 33, [20, 57], ⟨69, true, (11059/62500)⟩⟩, ⟨.polynomial 34, [23, 52], ⟨469, true, (185023/1000000)⟩⟩, ⟨.polynomial 58, [22, 52], ⟨149, true, (6809/62500)⟩⟩, ⟨.polynomial 55, [26], ⟨145, false, (50041/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [66, 18, 52, 93, 88, 12, 34], ⟨679, true, (1893/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [54, 77, 37, 94, 22, 23, 35], ⟨569, true, (102813/1000000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (102813/1000000)⟩, ⟨679, true, (1893/15625)⟩, ⟨145, false, (50041/100000)⟩, ⟨149, true, (6809/62500)⟩, ⟨469, true, (185023/1000000)⟩, ⟨69, true, (11059/62500)⟩, ⟨139, true, (194037/500000)⟩, ⟨248, true, (84649/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [55, 78, 38, 95, 30, 76, 13], ⟨689, true, (7651/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 17, 92, 18, 103, 9, 90], ⟨236, true, (32081/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [66, 20, 93, 41, 67, 60], ⟨156, false, (69507/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [66, 72, 93, 96, 15, 32, 85], ⟨347, true, (314399/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [67, 73, 94, 97, 21, 32, 8], ⟨467, true, (205819/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [68, 74, 95, 98, 59, 32, 5], ⟨567, true, (186421/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 27, 93, 4, 105, 40, 17], ⟨16, true, (44517/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 28, 94, 5, 42, 40, 29], ⟨67, true, (144333/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (144333/1000000)⟩, ⟨16, true, (44517/250000)⟩, ⟨567, true, (186421/1000000)⟩, ⟨467, true, (205819/1000000)⟩, ⟨347, true, (314399/1000000)⟩, ⟨156, false, (69507/100000)⟩, ⟨236, true, (32081/250000)⟩, ⟨689, true, (7651/50000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨67, true, (144333/1000000)⟩, ⟨16, true, (44517/250000)⟩, ⟨567, true, (186421/1000000)⟩, ⟨467, true, (205819/1000000)⟩, ⟨347, true, (314399/1000000)⟩, ⟨156, false, (69507/100000)⟩, ⟨236, true, (32081/250000)⟩, ⟨689, true, (7651/50000)⟩, ⟨679, true, (1893/15625)⟩, ⟨145, false, (50041/100000)⟩, ⟨149, true, (6809/62500)⟩, ⟨69, true, (11059/62500)⟩, ⟨139, true, (194037/500000)⟩, ⟨248, true, (84649/250000)⟩, ⟨58, true, (50519/100000)⟩, ⟨48, true, (38989/100000)⟩, ⟨168, true, (66097/500000)⟩, ⟨369, true, (8623/62500)⟩, ⟨346, true, (15789/100000)⟩, ⟨359, true, (6043/50000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 26, 27, 29, 32, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [28, 18, 53, 6, 28], ⟨346, false, (219333/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 41, 46, 5, 20, 42, 38], ⟨579, true, (23989/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 38, 4, 41, 68, 67, 66], ⟨27, true, (103793/1000000)⟩⟩, ⟨.polynomial 35, [64, 4, 49], ⟨13, true, (91017/250000)⟩⟩, ⟨.polynomial 36, [65, 4, 48], ⟨37, true, (330333/1000000)⟩⟩, ⟨.polynomial 56, [66, 16, 22], ⟨39, true, (50989/125000)⟩⟩, ⟨.polynomial 39, [7, 63, 22], ⟨18, true, (201631/500000)⟩⟩, ⟨.polynomial 40, [64, 18, 14], ⟨89, true, (105741/250000)⟩⟩]
def state31 : List Endpoint := [⟨89, true, (105741/250000)⟩, ⟨18, true, (201631/500000)⟩, ⟨39, true, (50989/125000)⟩, ⟨37, true, (330333/1000000)⟩, ⟨13, true, (91017/250000)⟩, ⟨27, true, (103793/1000000)⟩, ⟨579, true, (23989/250000)⟩, ⟨346, false, (219333/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [12, 53, 48], ⟨134, true, (500399/1000000)⟩⟩, ⟨.polynomial 43, [49, 12, 45], ⟨146, true, (391819/1000000)⟩⟩, ⟨.polynomial 44, [49, 12, 46], ⟨156, true, (372421/1000000)⟩⟩, ⟨.polynomial 45, [47, 46, 19], ⟨169, true, (19197/62500)⟩⟩, ⟨.polynomial 2, [3, 55, 61, 58, 11], ⟨138, true, (31451/250000)⟩⟩, ⟨.polynomial 3, [63, 50, 60, 54, 22], ⟨359, true, (121391/1000000)⟩⟩, ⟨.polynomial 57, [8, 51, 72, 0, 39], ⟨59, true, (104063/1000000)⟩⟩, ⟨.polynomial 49, [6, 71, 25, 10, 63, 74, 40], ⟨47, true, (148501/1000000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (148501/1000000)⟩, ⟨59, true, (104063/1000000)⟩, ⟨359, true, (121391/1000000)⟩, ⟨138, true, (31451/250000)⟩, ⟨169, true, (19197/62500)⟩, ⟨156, true, (372421/1000000)⟩, ⟨146, true, (391819/1000000)⟩, ⟨134, true, (500399/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 11, [7, 73, 6, 76, 62, 31, 46], ⟨346, true, (3167/20000)⟩⟩, ⟨.polynomial 50, [64, 74, 6, 77, 63, 31, 47], ⟨356, true, (17381/100000)⟩⟩, ⟨.polynomial 51, [64, 10, 6, 78, 30, 75, 48], ⟨369, true, (27621/200000)⟩⟩, ⟨.polynomial 13, [65, 32, 62, 73, 6, 72, 47], ⟨168, true, (132357/1000000)⟩⟩, ⟨.polynomial 15, [87, 66, 73, 16, 84, 11, 47], ⟨46, true, (144453/1000000)⟩⟩, ⟨.polynomial 17, [0, 8, 78, 12, 36, 67, 54], ⟨468, true, (76493/500000)⟩⟩, ⟨.polynomial 18, [42, 9, 79, 69, 36, 68, 55], ⟨568, true, (188489/1000000)⟩⟩, ⟨.polynomial 20, [85, 58, 70, 79, 19, 21, 54], ⟨379, true, (40441/200000)⟩⟩]
def state33 : List Endpoint := [⟨379, true, (40441/200000)⟩, ⟨568, true, (188489/1000000)⟩, ⟨468, true, (76493/500000)⟩, ⟨46, true, (144453/1000000)⟩, ⟨168, true, (132357/1000000)⟩, ⟨369, true, (27621/200000)⟩, ⟨356, true, (17381/100000)⟩, ⟨346, true, (3167/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [62, 80, 17, 22, 38, 59, 55], ⟨789, true, (82247/500000)⟩⟩, ⟨.polynomial 21, [86, 4, 8], ⟨34, true, (395803/1000000)⟩⟩, ⟨.polynomial 23, [10, 85, 66], ⟨14, true, (334501/1000000)⟩⟩, ⟨.polynomial 24, [6, 84, 5], ⟨48, true, (390439/1000000)⟩⟩, ⟨.polynomial 26, [48, 85, 5], ⟨58, true, (505323/1000000)⟩⟩, ⟨.polynomial 59, [35, 82, 12], ⟨234, true, (189837/500000)⟩⟩, ⟨.polynomial 28, [83, 81, 8], ⟨248, true, (169493/500000)⟩⟩, ⟨.polynomial 29, [76, 7, 66], ⟨139, true, (77641/200000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (77641/200000)⟩, ⟨248, true, (169493/500000)⟩, ⟨234, true, (189837/500000)⟩, ⟨58, true, (505323/1000000)⟩, ⟨48, true, (390439/1000000)⟩, ⟨14, true, (334501/1000000)⟩, ⟨34, true, (395803/1000000)⟩, ⟨789, true, (82247/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [20, 61], ⟨69, true, (177023/1000000)⟩⟩, ⟨.polynomial 34, [23, 56], ⟨469, true, (46437/250000)⟩⟩, ⟨.polynomial 58, [22, 56], ⟨149, true, (1703/15625)⟩⟩, ⟨.polynomial 55, [26], ⟨145, false, (499601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [70, 18, 56, 97, 92, 12, 34], ⟨679, true, (121201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [58, 81, 37, 98, 22, 23, 35], ⟨569, true, (25771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [59, 82, 38, 99, 30, 80, 13], ⟨689, true, (76573/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [71, 17, 96, 18, 107, 9, 94], ⟨236, true, (64203/500000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (64203/500000)⟩, ⟨689, true, (76573/500000)⟩, ⟨569, true, (25771/250000)⟩, ⟨679, true, (121201/1000000)⟩, ⟨145, false, (499601/1000000)⟩, ⟨149, true, (1703/15625)⟩, ⟨469, true, (46437/250000)⟩, ⟨69, true, (177023/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨236, true, (64203/500000)⟩, ⟨689, true, (76573/500000)⟩, ⟨569, true, (25771/250000)⟩, ⟨679, true, (121201/1000000)⟩, ⟨145, false, (499601/1000000)⟩, ⟨149, true, (1703/15625)⟩, ⟨469, true, (46437/250000)⟩, ⟨69, true, (177023/1000000)⟩, ⟨139, true, (77641/200000)⟩, ⟨248, true, (169493/500000)⟩, ⟨58, true, (505323/1000000)⟩, ⟨48, true, (390439/1000000)⟩, ⟨14, true, (334501/1000000)⟩, ⟨34, true, (395803/1000000)⟩, ⟨46, true, (144453/1000000)⟩, ⟨168, true, (132357/1000000)⟩, ⟨369, true, (27621/200000)⟩, ⟨346, true, (3167/20000)⟩, ⟨47, true, (148501/1000000)⟩, ⟨359, true, (121391/1000000)⟩, ⟨156, true, (372421/1000000)⟩, ⟨146, true, (391819/1000000)⟩, ⟨134, true, (500399/1000000)⟩, ⟨37, true, (330333/1000000)⟩, ⟨13, true, (91017/250000)⟩, ⟨27, true, (103793/1000000)⟩, ⟨16, true, (44517/250000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨158, false, (52059629949/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 20, 21, 23, 24, 26, 29, 30, 31, 35, 36, 37, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,1, true⟩, [37, 15, 64, 26, 38, 31], ⟨156, false, (347517/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [37, 43, 64, 67, 14, 23, 56], ⟨347, true, (157353/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [38, 44, 65, 68, 16, 23, 8], ⟨467, true, (206393/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [39, 45, 66, 69, 30, 23, 5], ⟨567, true, (46697/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 21, 64, 4, 76, 28, 16], ⟨16, true, (89091/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 22, 65, 5, 30, 28, 23], ⟨67, true, (144413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [41, 23, 66, 6, 41], ⟨346, false, (54823/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 54, 59, 5, 26, 55, 51], ⟨579, true, (24003/250000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (24003/250000)⟩, ⟨346, false, (54823/125000)⟩, ⟨67, true, (144413/1000000)⟩, ⟨16, true, (89091/500000)⟩, ⟨567, true, (46697/250000)⟩, ⟨467, true, (206393/1000000)⟩, ⟨347, true, (157353/500000)⟩, ⟨156, false, (347517/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 51, 4, 54, 81, 80, 79], ⟨27, true, (51897/500000)⟩⟩, ⟨.polynomial 35, [77, 4, 62], ⟨13, true, (182091/500000)⟩⟩, ⟨.polynomial 36, [78, 4, 61], ⟨37, true, (330413/1000000)⟩⟩, ⟨.polynomial 56, [79, 18, 27], ⟨39, true, (6377/15625)⟩⟩, ⟨.polynomial 39, [7, 76, 27], ⟨18, true, (403539/1000000)⟩⟩, ⟨.polynomial 40, [77, 20, 14], ⟨89, true, (423169/1000000)⟩⟩, ⟨.polynomial 42, [12, 66, 61], ⟨134, true, (250353/500000)⟩⟩, ⟨.polynomial 43, [62, 12, 58], ⟨146, true, (392393/1000000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (392393/1000000)⟩, ⟨134, true, (250353/500000)⟩, ⟨89, true, (423169/1000000)⟩, ⟨18, true, (403539/1000000)⟩, ⟨39, true, (6377/15625)⟩, ⟨37, true, (330413/1000000)⟩, ⟨13, true, (182091/500000)⟩, ⟨27, true, (51897/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 44, [62, 12, 59], ⟨156, true, (93197/250000)⟩⟩, ⟨.polynomial 45, [60, 59, 20], ⟨169, true, (307201/1000000)⟩⟩, ⟨.polynomial 2, [3, 68, 74, 71, 11], ⟨138, true, (125893/1000000)⟩⟩, ⟨.polynomial 3, [76, 63, 73, 67, 23], ⟨359, true, (121587/1000000)⟩⟩, ⟨.polynomial 57, [8, 64, 85, 0, 52], ⟨59, true, (104171/1000000)⟩⟩, ⟨.polynomial 49, [6, 84, 26, 10, 76, 87, 53], ⟨47, true, (74289/500000)⟩⟩, ⟨.polynomial 11, [7, 86, 6, 89, 75, 33, 59], ⟨346, true, (158527/1000000)⟩⟩, ⟨.polynomial 50, [77, 87, 6, 90, 76, 33, 60], ⟨356, true, (10867/62500)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (10867/62500)⟩, ⟨346, true, (158527/1000000)⟩, ⟨47, true, (74289/500000)⟩, ⟨59, true, (104171/1000000)⟩, ⟨359, true, (121587/1000000)⟩, ⟨138, true, (125893/1000000)⟩, ⟨169, true, (307201/1000000)⟩, ⟨156, true, (93197/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [77, 10, 6, 91, 32, 88, 61], ⟨369, true, (17269/125000)⟩⟩, ⟨.polynomial 13, [78, 34, 75, 86, 6, 85, 60], ⟨168, true, (5297/40000)⟩⟩, ⟨.polynomial 15, [100, 79, 86, 16, 97, 11, 60], ⟨46, true, (2258/15625)⟩⟩, ⟨.polynomial 17, [0, 8, 91, 12, 38, 80, 67], ⟨468, true, (76569/500000)⟩⟩, ⟨.polynomial 18, [55, 9, 92, 82, 38, 81, 68], ⟨568, true, (94269/500000)⟩⟩, ⟨.polynomial 20, [98, 71, 83, 92, 19, 21, 67], ⟨379, true, (50563/250000)⟩⟩, ⟨.polynomial 53, [75, 93, 17, 22, 40, 72, 68], ⟨789, true, (164587/1000000)⟩⟩, ⟨.polynomial 21, [99, 4, 8], ⟨34, true, (396039/1000000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (396039/1000000)⟩, ⟨789, true, (164587/1000000)⟩, ⟨379, true, (50563/250000)⟩, ⟨568, true, (94269/500000)⟩, ⟨468, true, (76569/500000)⟩, ⟨46, true, (2258/15625)⟩, ⟨168, true, (5297/40000)⟩, ⟨369, true, (17269/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨34, true, (396039/1000000)⟩, ⟨789, true, (164587/1000000)⟩, ⟨379, true, (50563/250000)⟩, ⟨568, true, (94269/500000)⟩, ⟨468, true, (76569/500000)⟩, ⟨46, true, (2258/15625)⟩, ⟨168, true, (5297/40000)⟩, ⟨369, true, (17269/125000)⟩, ⟨356, true, (10867/62500)⟩, ⟨346, true, (158527/1000000)⟩, ⟨47, true, (74289/500000)⟩, ⟨59, true, (104171/1000000)⟩, ⟨359, true, (121587/1000000)⟩, ⟨169, true, (307201/1000000)⟩, ⟨156, true, (93197/250000)⟩, ⟨146, true, (392393/1000000)⟩, ⟨134, true, (250353/500000)⟩, ⟨89, true, (423169/1000000)⟩, ⟨37, true, (330413/1000000)⟩, ⟨13, true, (182091/500000)⟩, ⟨27, true, (51897/500000)⟩, ⟨579, true, (24003/250000)⟩, ⟨67, true, (144413/1000000)⟩, ⟨236, true, (64203/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 32, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [10, 62, 43], ⟨14, true, (167289/500000)⟩⟩, ⟨.polynomial 24, [6, 61, 5], ⟨48, true, (7813/20000)⟩⟩, ⟨.polynomial 26, [26, 62, 5], ⟨58, true, (126343/250000)⟩⟩, ⟨.polynomial 59, [26, 59, 12], ⟨234, true, (379933/1000000)⟩⟩, ⟨.polynomial 28, [60, 58, 8], ⟨248, true, (169569/500000)⟩⟩, ⟨.polynomial 29, [53, 7, 43], ⟨139, true, (97063/250000)⟩⟩, ⟨.polynomial 33, [19, 38], ⟨69, true, (177051/1000000)⟩⟩, ⟨.polynomial 34, [22, 34], ⟨469, true, (9301/50000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (9301/50000)⟩, ⟨69, true, (177051/1000000)⟩, ⟨139, true, (97063/250000)⟩, ⟨248, true, (169569/500000)⟩, ⟨234, true, (379933/1000000)⟩, ⟨58, true, (126343/250000)⟩, ⟨48, true, (7813/20000)⟩, ⟨14, true, (167289/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [21, 34], ⟨149, true, (10901/100000)⟩⟩, ⟨.polynomial 55, [25], ⟨145, false, (249647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [47, 18, 34, 74, 69, 12, 31], ⟨679, true, (121219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [36, 58, 33, 75, 22, 23, 32], ⟨569, true, (6449/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [37, 59, 34, 76, 29, 57, 13], ⟨689, true, (153191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [48, 17, 73, 18, 83, 9, 71], ⟨236, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [46, 52, 73, 76, 14, 30, 65], ⟨347, true, (157411/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [47, 53, 74, 77, 20, 30, 7], ⟨467, true, (12913/62500)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (12913/62500)⟩, ⟨347, true, (157411/500000)⟩, ⟨236, true, (64219/500000)⟩, ⟨689, true, (153191/1000000)⟩, ⟨569, true, (6449/62500)⟩, ⟨679, true, (121219/1000000)⟩, ⟨145, false, (249647/500000)⟩, ⟨149, true, (10901/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [48, 54, 75, 78, 40, 30, 4], ⟨567, true, (46731/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 26, 73, 3, 85, 36, 16], ⟨16, true, (7129/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 27, 74, 4, 38, 36, 28], ⟨67, true, (72221/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [50, 28, 75, 5, 50], ⟨346, false, (54819/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 63, 68, 5, 32, 64, 60], ⟨579, true, (96033/1000000)⟩⟩, ⟨.polynomial 35, [85, 3, 70], ⟨13, true, (14569/40000)⟩⟩, ⟨.polynomial 36, [86, 3, 69], ⟨37, true, (165221/500000)⟩⟩, ⟨.polynomial 56, [87, 16, 30], ⟨39, true, (408203/1000000)⟩⟩]
def state42 : List Endpoint := [⟨39, true, (408203/1000000)⟩, ⟨37, true, (165221/500000)⟩, ⟨13, true, (14569/40000)⟩, ⟨579, true, (96033/1000000)⟩, ⟨346, false, (54819/125000)⟩, ⟨67, true, (72221/500000)⟩, ⟨16, true, (7129/40000)⟩, ⟨567, true, (46731/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [6, 84, 30], ⟨18, true, (8073/20000)⟩⟩, ⟨.polynomial 40, [85, 18, 12], ⟨89, true, (211621/500000)⟩⟩, ⟨.polynomial 42, [11, 74, 69], ⟨134, true, (250411/500000)⟩⟩, ⟨.polynomial 43, [70, 11, 66], ⟨146, true, (12269/31250)⟩⟩, ⟨.polynomial 44, [70, 11, 67], ⟨156, true, (93231/250000)⟩⟩, ⟨.polynomial 45, [68, 67, 18], ⟨169, true, (307219/1000000)⟩⟩, ⟨.polynomial 2, [3, 76, 82, 79, 10], ⟨138, true, (62963/500000)⟩⟩, ⟨.polynomial 3, [84, 71, 81, 75, 21], ⟨359, true, (60831/500000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (60831/500000)⟩, ⟨138, true, (62963/500000)⟩, ⟨169, true, (307219/1000000)⟩, ⟨156, true, (93231/250000)⟩, ⟨146, true, (12269/31250)⟩, ⟨134, true, (250411/500000)⟩, ⟨89, true, (211621/500000)⟩, ⟨18, true, (8073/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨359, true, (60831/500000)⟩, ⟨138, true, (62963/500000)⟩, ⟨169, true, (307219/1000000)⟩, ⟨156, true, (93231/250000)⟩, ⟨146, true, (12269/31250)⟩, ⟨134, true, (250411/500000)⟩, ⟨89, true, (211621/500000)⟩, ⟨18, true, (8073/20000)⟩, ⟨39, true, (408203/1000000)⟩, ⟨37, true, (165221/500000)⟩, ⟨13, true, (14569/40000)⟩, ⟨579, true, (96033/1000000)⟩, ⟨67, true, (72221/500000)⟩, ⟨236, true, (64219/500000)⟩, ⟨149, true, (10901/100000)⟩, ⟨139, true, (97063/250000)⟩, ⟨248, true, (169569/500000)⟩, ⟨58, true, (126343/250000)⟩, ⟨48, true, (7813/20000)⟩, ⟨27, true, (51897/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 23, 26, 27, 29, 30, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [8, 36, 57, 0, 24], ⟨59, true, (26053/250000)⟩⟩, ⟨.polynomial 49, [6, 56, 15, 10, 48, 59, 25], ⟨47, true, (148607/1000000)⟩⟩, ⟨.polynomial 11, [7, 58, 6, 61, 47, 20, 31], ⟨346, true, (79297/500000)⟩⟩, ⟨.polynomial 50, [49, 59, 6, 62, 48, 20, 32], ⟨356, true, (34779/200000)⟩⟩, ⟨.polynomial 51, [49, 10, 6, 63, 19, 60, 33], ⟨369, true, (138169/1000000)⟩⟩, ⟨.polynomial 13, [50, 21, 47, 58, 6, 57, 32], ⟨168, true, (132451/1000000)⟩⟩, ⟨.polynomial 15, [71, 51, 58, 16, 69, 11, 32], ⟨46, true, (28907/200000)⟩⟩, ⟨.polynomial 17, [0, 8, 63, 12, 25, 52, 39], ⟨468, true, (30639/200000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (30639/200000)⟩, ⟨46, true, (28907/200000)⟩, ⟨168, true, (132451/1000000)⟩, ⟨369, true, (138169/1000000)⟩, ⟨356, true, (34779/200000)⟩, ⟨346, true, (79297/500000)⟩, ⟨47, true, (148607/1000000)⟩, ⟨59, true, (26053/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 18, [28, 9, 64, 54, 25, 53, 40], ⟨568, true, (47139/250000)⟩⟩, ⟨.polynomial 20, [70, 43, 55, 64, 19, 20, 39], ⟨379, true, (20227/100000)⟩⟩, ⟨.polynomial 53, [47, 65, 17, 21, 27, 44, 40], ⟨789, true, (164623/1000000)⟩⟩, ⟨.polynomial 21, [71, 4, 8], ⟨34, true, (396129/1000000)⟩⟩, ⟨.polynomial 23, [10, 70, 51], ⟨14, true, (334607/1000000)⟩⟩, ⟨.polynomial 24, [6, 69, 5], ⟨48, true, (39073/100000)⟩⟩, ⟨.polynomial 26, [34, 70, 5], ⟨58, true, (50539/100000)⟩⟩, ⟨.polynomial 59, [28, 67, 12], ⟨234, true, (5938/15625)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (5938/15625)⟩, ⟨58, true, (50539/100000)⟩, ⟨48, true, (39073/100000)⟩, ⟨14, true, (334607/1000000)⟩, ⟨34, true, (396129/1000000)⟩, ⟨789, true, (164623/1000000)⟩, ⟨379, true, (20227/100000)⟩, ⟨568, true, (47139/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [68, 66, 8], ⟨248, true, (67839/200000)⟩⟩, ⟨.polynomial 33, [19, 45], ⟨69, true, (177061/1000000)⟩⟩, ⟨.polynomial 34, [22, 41], ⟨469, true, (93061/500000)⟩⟩, ⟨.polynomial 58, [21, 41], ⟨149, true, (13627/125000)⟩⟩, ⟨.polynomial 55, [25], ⟨145, false, (249589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [54, 17, 41, 81, 76, 11, 32], ⟨679, true, (60613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [43, 65, 34, 82, 21, 22, 33], ⟨569, true, (51611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [44, 66, 35, 83, 29, 64, 12], ⟨689, true, (153207/1000000)⟩⟩]
def state46 : List Endpoint := [⟨689, true, (153207/1000000)⟩, ⟨569, true, (51611/500000)⟩, ⟨679, true, (60613/500000)⟩, ⟨145, false, (249589/500000)⟩, ⟨149, true, (13627/125000)⟩, ⟨469, true, (93061/500000)⟩, ⟨69, true, (177061/1000000)⟩, ⟨248, true, (67839/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [55, 16, 80, 17, 90, 8, 78], ⟨236, true, (2569/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [53, 59, 80, 83, 13, 30, 72], ⟨347, true, (157433/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [54, 60, 81, 84, 19, 30, 7], ⟨467, true, (20669/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [55, 61, 82, 85, 47, 30, 4], ⟨567, true, (7479/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 25, 80, 3, 92, 38, 15], ⟨16, true, (178241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 26, 81, 4, 48, 38, 27], ⟨67, true, (36113/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [57, 27, 82, 5, 57], ⟨346, false, (21927/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 70, 75, 5, 31, 71, 67], ⟨579, true, (96041/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (96041/1000000)⟩, ⟨346, false, (21927/50000)⟩, ⟨67, true, (36113/250000)⟩, ⟨16, true, (178241/1000000)⟩, ⟨567, true, (7479/40000)⟩, ⟨467, true, (20669/100000)⟩, ⟨347, true, (157433/500000)⟩, ⟨236, true, (2569/20000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (96041/1000000)⟩, ⟨346, false, (21927/50000)⟩, ⟨67, true, (36113/250000)⟩, ⟨16, true, (178241/1000000)⟩, ⟨567, true, (7479/40000)⟩, ⟨467, true, (20669/100000)⟩, ⟨347, true, (157433/500000)⟩, ⟨236, true, (2569/20000)⟩, ⟨689, true, (153207/1000000)⟩, ⟨679, true, (60613/500000)⟩, ⟨145, false, (249589/500000)⟩, ⟨149, true, (13627/125000)⟩, ⟨469, true, (93061/500000)⟩, ⟨69, true, (177061/1000000)⟩, ⟨248, true, (67839/200000)⟩, ⟨58, true, (50539/100000)⟩, ⟨48, true, (39073/100000)⟩, ⟨168, true, (132451/1000000)⟩, ⟨369, true, (138169/1000000)⟩, ⟨27, true, (51897/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨37, false, (124149/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨169, false, (371374867742899/690250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3397296138403/13805000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 26, 27, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [60, 3, 45], ⟨13, true, (364241/1000000)⟩⟩, ⟨.polynomial 36, [61, 3, 44], ⟨37, true, (82613/250000)⟩⟩, ⟨.polynomial 56, [62, 15, 20], ⟨39, true, (40823/100000)⟩⟩, ⟨.polynomial 39, [6, 59, 20], ⟨18, true, (100923/250000)⟩⟩, ⟨.polynomial 40, [60, 17, 12], ⟨89, true, (105817/250000)⟩⟩, ⟨.polynomial 42, [11, 49, 44], ⟨134, true, (250433/500000)⟩⟩, ⟨.polynomial 43, [45, 11, 41], ⟨146, true, (39269/100000)⟩⟩, ⟨.polynomial 44, [45, 11, 42], ⟨156, true, (14919/40000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (14919/40000)⟩, ⟨146, true, (39269/100000)⟩, ⟨134, true, (250433/500000)⟩, ⟨89, true, (105817/250000)⟩, ⟨18, true, (100923/250000)⟩, ⟨39, true, (40823/100000)⟩, ⟨37, true, (82613/250000)⟩, ⟨13, true, (364241/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [43, 42, 17], ⟨169, true, (153613/500000)⟩⟩, ⟨.polynomial 2, [3, 51, 57, 54, 10], ⟨138, true, (125939/1000000)⟩⟩, ⟨.polynomial 3, [59, 46, 56, 50, 20], ⟨359, true, (12169/100000)⟩⟩, ⟨.polynomial 57, [8, 47, 68, 0, 35], ⟨59, true, (104227/1000000)⟩⟩, ⟨.polynomial 49, [6, 67, 23, 10, 59, 70, 36], ⟨47, true, (148617/1000000)⟩⟩, ⟨.polynomial 10, [66, 69, 6, 75, 65, 9, 44], ⟨126, true, (157013/1000000)⟩⟩, ⟨.polynomial 60, [66, 9, 26, 76, 65, 70, 45], ⟨269, true, (4093/40000)⟩⟩, ⟨.polynomial 11, [9, 71, 8, 74, 60, 31, 44], ⟨346, true, (158619/1000000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (158619/1000000)⟩, ⟨269, true, (4093/40000)⟩, ⟨126, true, (157013/1000000)⟩, ⟨47, true, (148617/1000000)⟩, ⟨59, true, (104227/1000000)⟩, ⟨359, true, (12169/100000)⟩, ⟨138, true, (125939/1000000)⟩, ⟨169, true, (153613/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [62, 72, 8, 75, 61, 31, 45], ⟨356, true, (173903/1000000)⟩⟩, ⟨.polynomial 13, [62, 31, 59, 70, 7, 69, 44], ⟨168, true, (132461/1000000)⟩⟩, ⟨.polynomial 15, [83, 63, 70, 17, 81, 12, 44], ⟨46, true, (144543/1000000)⟩⟩, ⟨.polynomial 17, [0, 9, 75, 13, 35, 64, 51], ⟨468, true, (153217/1000000)⟩⟩, ⟨.polynomial 18, [40, 10, 76, 66, 35, 65, 52], ⟨568, true, (188563/1000000)⟩⟩, ⟨.polynomial 20, [82, 55, 67, 76, 20, 21, 51], ⟨379, true, (202277/1000000)⟩⟩, ⟨.polynomial 53, [59, 77, 18, 22, 37, 56, 52], ⟨789, true, (164637/1000000)⟩⟩, ⟨.polynomial 21, [83, 4, 7], ⟨34, true, (198081/500000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (198081/500000)⟩, ⟨789, true, (164637/1000000)⟩, ⟨379, true, (202277/1000000)⟩, ⟨568, true, (188563/1000000)⟩, ⟨468, true, (153217/1000000)⟩, ⟨46, true, (144543/1000000)⟩, ⟨168, true, (132461/1000000)⟩, ⟨356, true, (173903/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [11, 82, 63], ⟨14, true, (334617/1000000)⟩⟩, ⟨.polynomial 24, [6, 81, 5], ⟨48, true, (9769/25000)⟩⟩, ⟨.polynomial 26, [46, 82, 5], ⟨58, true, (505397/1000000)⟩⟩, ⟨.polynomial 59, [34, 79, 11], ⟨234, true, (380069/1000000)⟩⟩, ⟨.polynomial 33, [19, 56], ⟨69, true, (88533/500000)⟩⟩, ⟨.polynomial 34, [22, 52], ⟨469, true, (186161/1000000)⟩⟩, ⟨.polynomial 58, [21, 52], ⟨149, true, (54509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [64, 14, 51, 91, 86, 9, 31], ⟨679, true, (121229/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (121229/1000000)⟩, ⟨149, true, (54509/500000)⟩, ⟨469, true, (186161/1000000)⟩, ⟨69, true, (88533/500000)⟩, ⟨234, true, (380069/1000000)⟩, ⟨58, true, (505397/1000000)⟩, ⟨48, true, (9769/25000)⟩, ⟨14, true, (334617/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [53, 75, 34, 92, 20, 21, 32], ⟨569, true, (25809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [54, 76, 35, 93, 28, 74, 10], ⟨689, true, (153213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 14, 90, 15, 100, 6, 88], ⟨236, true, (25691/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [63, 69, 90, 93, 98, 21, 20], ⟨267, true, (1699/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [64, 70, 91, 94, 12, 30, 83], ⟨347, true, (314883/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [65, 71, 92, 95, 18, 30, 7], ⟨467, true, (646/3125)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [66, 72, 93, 96, 58, 30, 5], ⟨567, true, (93497/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 23, 91, 4, 103, 38, 14], ⟨16, true, (178247/1000000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (178247/1000000)⟩, ⟨567, true, (93497/500000)⟩, ⟨467, true, (646/3125)⟩, ⟨347, true, (314883/1000000)⟩, ⟨267, true, (1699/15625)⟩, ⟨236, true, (25691/200000)⟩, ⟨689, true, (153213/1000000)⟩, ⟨569, true, (25809/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨16, true, (178247/1000000)⟩, ⟨567, true, (93497/500000)⟩, ⟨467, true, (646/3125)⟩, ⟨347, true, (314883/1000000)⟩, ⟨267, true, (1699/15625)⟩, ⟨236, true, (25691/200000)⟩, ⟨689, true, (153213/1000000)⟩, ⟨679, true, (121229/1000000)⟩, ⟨149, true, (54509/500000)⟩, ⟨469, true, (186161/1000000)⟩, ⟨69, true, (88533/500000)⟩, ⟨58, true, (505397/1000000)⟩, ⟨48, true, (9769/25000)⟩, ⟨168, true, (132461/1000000)⟩, ⟨346, true, (158619/1000000)⟩, ⟨47, true, (148617/1000000)⟩, ⟨359, true, (12169/100000)⟩, ⟨37, true, (82613/250000)⟩, ⟨27, true, (51897/500000)⟩, ⟨56, true, (111917/500000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2611937041581/5500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 22, 24, 27, 29, 38, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [23, 14, 45, 5, 18, 17, 15], ⟨67, true, (18057/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,4, true⟩, [24, 15, 46, 6, 24], ⟨346, false, (87707/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [23, 36, 40, 5, 18, 37, 34], ⟨579, true, (24011/250000)⟩⟩, ⟨.polynomial 35, [56, 3, 42], ⟨13, true, (364247/1000000)⟩⟩, ⟨.polynomial 36, [57, 3, 41], ⟨37, true, (41307/125000)⟩⟩, ⟨.polynomial 39, [5, 54, 18], ⟨18, true, (100927/250000)⟩⟩, ⟨.polynomial 40, [55, 16, 12], ⟨89, true, (423279/1000000)⟩⟩, ⟨.polynomial 61, [12, 11, 44], ⟨237, true, (330191/1000000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (330191/1000000)⟩, ⟨89, true, (423279/1000000)⟩, ⟨18, true, (100927/250000)⟩, ⟨37, true, (41307/125000)⟩, ⟨13, true, (364247/1000000)⟩, ⟨579, true, (24011/250000)⟩, ⟨346, false, (87707/200000)⟩, ⟨67, true, (18057/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [11, 46, 42], ⟨134, true, (500883/1000000)⟩⟩, ⟨.polynomial 43, [43, 11, 40], ⟨146, true, (4909/12500)⟩⟩, ⟨.polynomial 44, [43, 11, 41], ⟨156, true, (186497/500000)⟩⟩, ⟨.polynomial 45, [42, 41, 18], ⟨169, true, (307229/1000000)⟩⟩, ⟨.polynomial 2, [3, 48, 54, 51, 10], ⟨138, true, (15743/125000)⟩⟩, ⟨.polynomial 49, [4, 61, 21, 8, 54, 64, 33], ⟨47, true, (148621/1000000)⟩⟩, ⟨.polynomial 10, [60, 63, 4, 69, 59, 8, 41], ⟨126, true, (78509/500000)⟩⟩, ⟨.polynomial 60, [60, 8, 24, 70, 59, 64, 42], ⟨269, true, (102331/1000000)⟩⟩]
def state54 : List Endpoint := [⟨269, true, (102331/1000000)⟩, ⟨126, true, (78509/500000)⟩, ⟨47, true, (148621/1000000)⟩, ⟨138, true, (15743/125000)⟩, ⟨169, true, (307229/1000000)⟩, ⟨156, true, (186497/500000)⟩, ⟨146, true, (4909/12500)⟩, ⟨134, true, (500883/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 11, [7, 65, 6, 68, 55, 28, 41], ⟨346, true, (158629/1000000)⟩⟩, ⟨.polynomial 50, [57, 66, 6, 69, 56, 28, 42], ⟨356, true, (86953/500000)⟩⟩, ⟨.polynomial 15, [76, 57, 63, 14, 74, 9, 40], ⟨46, true, (72273/500000)⟩⟩, ⟨.polynomial 17, [0, 6, 68, 10, 31, 58, 47], ⟨468, true, (6129/40000)⟩⟩, ⟨.polynomial 20, [74, 50, 60, 68, 16, 17, 46], ⟨379, true, (202279/1000000)⟩⟩, ⟨.polynomial 23, [7, 72, 55], ⟨14, true, (334621/1000000)⟩⟩, ⟨.polynomial 24, [3, 71, 2], ⟨48, true, (390771/1000000)⟩⟩, ⟨.polynomial 59, [28, 68, 6], ⟨234, true, (95021/250000)⟩⟩]
def state55 : List Endpoint := [⟨234, true, (95021/250000)⟩, ⟨48, true, (390771/1000000)⟩, ⟨14, true, (334621/1000000)⟩, ⟨379, true, (202279/1000000)⟩, ⟨468, true, (6129/40000)⟩, ⟨46, true, (72273/500000)⟩, ⟨356, true, (86953/500000)⟩, ⟨346, true, (158629/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨234, true, (95021/250000)⟩, ⟨48, true, (390771/1000000)⟩, ⟨14, true, (334621/1000000)⟩, ⟨379, true, (202279/1000000)⟩, ⟨468, true, (6129/40000)⟩, ⟨46, true, (72273/500000)⟩, ⟨356, true, (86953/500000)⟩, ⟨346, true, (158629/1000000)⟩, ⟨269, true, (102331/1000000)⟩, ⟨126, true, (78509/500000)⟩, ⟨169, true, (307229/1000000)⟩, ⟨237, true, (330191/1000000)⟩, ⟨13, true, (364247/1000000)⟩, ⟨579, true, (24011/250000)⟩, ⟨56, true, (111917/500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 20, 21, 43, 47, 48, 51, 53, 54, 55, 56, 58, 60, 61, 62, 63, 66, 67, 69, 71, 72, 73, 74, 75, 77, 80, 81, 83] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 28, [29, 28, 4], ⟨248, true, (13569/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 7,9, true⟩, [19, 7, 15, 36, 32, 4, 14], ⟨679, true, (12123/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [19, 6, 34, 7, 40, 2, 32], ⟨236, true, (128457/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [19, 22, 34, 37, 39, 12, 11], ⟨267, true, (108739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [19, 11, 33, 1, 41, 16, 6], ⟨16, true, (178249/1000000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (178249/1000000)⟩, ⟨267, true, (108739/1000000)⟩, ⟨236, true, (128457/1000000)⟩, ⟨679, true, (12123/100000)⟩, ⟨248, true, (13569/40000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-364247/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-390771/1000000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-95021/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-128457/1000000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-307229/1000000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-178249/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-330191/1000000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-202279/1000000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-108739/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-12123/100000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor27 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-13569/40000),[])]
def factor33 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor39 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (364247/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((364247/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (390771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((390771/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (95021/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((95021/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (128457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((128457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (307229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((307229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (178249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((178249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (330191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((330191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (202279/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((202279/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (108739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((108739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (12123/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((12123/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (13569/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((13569/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((147697/1000000),(155683/1000000)), ((139601/1000000),(17431/100000)), ((835623/1000000),(860389/1000000)), ((375859/500000),(795037/1000000)), ((793379/1000000),(21527/25000)), ((752187/1000000),(197431/250000)), ((121181/250000),(25129/50000)), ((58187/250000),(236721/1000000)), ((21381/100000),(38841/125000)), ((603107/1000000),(5587/8000)), ((955379/1000000),1), ((65941/500000),(69893/500000)), ((83761/200000),(243253/500000)), ((980479/1000000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(442853/1000000)), ((529671/1000000),(220/251)), ((128569/250000),(220/251)), ((529671/1000000),(220/251)), ((76029/125000),(220/251)), ((43301/200000),(161721/250000)), ((31/251),(134121/250000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(121431/250000)), ((370523/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(230461/500000)⟩, ⟨0,5,true,(269539/500000)⟩, ⟨1,3,true,(128569/250000)⟩, ⟨1,11,false,(121431/250000)⟩, ⟨2,0,false,(48971/125000)⟩, ⟨2,5,true,(76029/125000)⟩, ⟨2,12,true,(370523/1000000)⟩, ⟨3,1,false,(442853/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(442853/1000000)), ((557147/1000000),(220/251)), ((128569/250000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((16083/62500),(161721/250000)), ((42649/250000),(514761/1000000)), ((31/251),(110777/200000)), ((370523/1000000),(156699/200000)), ((725653/1000000),1), ((31/251),(121431/250000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(557147/1000000)⟩, ⟨4,10,true,(725653/1000000)⟩, ⟨5,4,true,(151977/250000)⟩, ⟨5,5,false,(204049/250000)⟩, ⟨5,13,true,(879949/1000000)⟩, ⟨6,7,true,(42649/250000)⟩, ⟨7,7,false,(514761/1000000)⟩, ⟨8,6,true,(16083/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(442853/1000000)), ((557147/1000000),(220/251)), ((128569/250000),(220/251)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((132317/500000),(72419/125000)), ((42649/250000),(470467/1000000)), ((134259/1000000),(431969/1000000)), ((438507/1000000),(749243/1000000)), ((725653/1000000),1), ((31/251),(121431/250000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup2 : List Cut := [⟨9,6,false,(72419/125000)⟩, ⟨9,7,false,(470467/1000000)⟩, ⟨10,9,true,(438507/1000000)⟩, ⟨11,8,true,(134259/1000000)⟩, ⟨12,8,false,(542263/1000000)⟩, ⟨13,6,true,(132317/500000)⟩, ⟨14,8,false,(431969/1000000)⟩, ⟨15,9,false,(749243/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((31/251),(6009/20000)), ((557147/1000000),(220/251)), ((155077/250000),(204049/250000)), ((151977/250000),(220/251)), ((76029/125000),(204049/250000)), ((89223/200000),(72419/125000)), ((43301/200000),(174871/500000)), ((134259/1000000),(11037/31250)), ((461527/1000000),(749243/1000000)), ((725653/1000000),1), ((31/251),(121431/250000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup3 : List Cut := [⟨16,7,true,(43301/200000)⟩, ⟨17,8,false,(11037/31250)⟩, ⟨17,9,true,(461527/1000000)⟩, ⟨18,1,false,(6009/20000)⟩, ⟨18,3,true,(155077/250000)⟩, ⟨18,6,true,(89223/200000)⟩, ⟨18,7,false,(174871/500000)⟩, ⟨19,3,false,(204049/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(48971/125000)), ((135037/1000000),(6009/20000)), ((151977/250000),(865741/1000000)), ((155077/250000),(203051/250000)), ((307729/500000),(865741/1000000)), ((155077/250000),(203051/250000)), ((89223/200000),(72419/125000)), ((43301/200000),(174871/500000)), ((134259/1000000),(11037/31250)), ((461527/1000000),(749243/1000000)), ((725653/1000000),1), ((31/251),(121431/250000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup4 : List Cut := [⟨19,5,true,(155077/250000)⟩, ⟨20,2,true,(151977/250000)⟩, ⟨21,2,false,(865741/1000000)⟩, ⟨22,4,false,(865741/1000000)⟩, ⟨23,3,false,(203051/250000)⟩, ⟨23,4,true,(307729/500000)⟩, ⟨24,5,false,(203051/250000)⟩, ⟨25,1,true,(135037/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(6009/20000)), ((164581/250000),(865741/1000000)), ((155077/250000),(203051/250000)), ((155077/250000),(865741/1000000)), ((155077/250000),(203051/250000)), ((89223/200000),(72419/125000)), ((43301/200000),(174871/500000)), ((134259/1000000),(11037/31250)), ((115879/250000),(749243/1000000)), ((725653/1000000),1), ((31/251),(421433/1000000)), ((370523/1000000),(31657/55000)), ((879949/1000000),1)]
def cutGroup5 : List Cut := [⟨26,2,true,(164581/250000)⟩, ⟨27,9,true,(115879/250000)⟩, ⟨28,4,true,(155077/250000)⟩, ⟨29,0,true,(63637/500000)⟩, ⟨30,1,true,(6789/50000)⟩, ⟨0,0,false,(39147/100000)⟩, ⟨1,11,false,(421433/1000000)⟩, ⟨2,0,false,(163739/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(6009/20000)), ((164581/250000),(432097/500000)), ((155077/250000),(203051/250000)), ((26091/40000),(865741/1000000)), ((155077/250000),(797121/1000000)), ((89223/200000),(72419/125000)), ((43301/200000),(174871/500000)), ((134259/1000000),(11037/31250)), ((115879/250000),(749243/1000000)), ((826423/1000000),1), ((31851/250000),(419683/1000000)), ((20367/50000),(31657/55000)), ((906379/1000000),1)]
def cutGroup6 : List Cut := [⟨2,12,true,(20367/50000)⟩, ⟨31,11,true,(31851/250000)⟩, ⟨32,11,false,(419683/1000000)⟩, ⟨4,2,false,(432097/500000)⟩, ⟨4,10,true,(826423/1000000)⟩, ⟨5,4,true,(26091/40000)⟩, ⟨5,5,false,(797121/1000000)⟩, ⟨5,13,true,(906379/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63637/500000),(163739/500000)), ((6789/50000),(6009/20000)), ((4829/6250),(432097/500000)), ((155077/250000),(203051/250000)), ((26091/40000),(865741/1000000)), ((334987/500000),(797121/1000000)), ((89223/200000),(256401/500000)), ((43301/200000),(4344/15625)), ((138837/1000000),(11037/31250)), ((259717/500000),(749243/1000000)), ((826423/1000000),1), ((31851/250000),(419683/1000000)), ((20367/50000),(31657/55000)), ((906379/1000000),1)]
def cutGroup7 : List Cut := [⟨9,2,true,(4829/6250)⟩, ⟨9,5,true,(334987/500000)⟩, ⟨9,6,false,(256401/500000)⟩, ⟨9,7,false,(4344/15625)⟩, ⟨11,8,true,(138837/1000000)⟩, ⟨33,9,true,(242043/500000)⟩, ⟨34,9,true,(19483/40000)⟩, ⟨35,9,true,(259717/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63637/500000),(30707/125000)), ((6789/50000),(17431/100000)), ((4829/6250),(432097/500000)), ((375859/500000),(203051/250000)), ((26091/40000),(865741/1000000)), ((334987/500000),(797121/1000000)), ((121181/250000),(256401/500000)), ((220331/1000000),(4344/15625)), ((138837/1000000),(38841/125000)), ((259717/500000),(709449/1000000)), ((826423/1000000),1), ((31851/250000),(256707/1000000)), ((20367/50000),(31657/55000)), ((906379/1000000),1)]
def cutGroup8 : List Cut := [⟨15,9,false,(709449/1000000)⟩, ⟨16,0,false,(30707/125000)⟩, ⟨16,7,true,(220331/1000000)⟩, ⟨16,11,false,(256707/1000000)⟩, ⟨17,8,false,(38841/125000)⟩, ⟨18,1,false,(17431/100000)⟩, ⟨18,3,true,(375859/500000)⟩, ⟨18,6,true,(121181/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63837/500000),(30707/125000)), ((6789/50000),(17431/100000)), ((4829/6250),(21527/25000)), ((375859/500000),(797121/1000000)), ((26091/40000),(21527/25000)), ((375859/500000),(797121/1000000)), ((121181/250000),(256401/500000)), ((220331/1000000),(246719/1000000)), ((138837/1000000),(38841/125000)), ((259717/500000),(709449/1000000)), ((826423/1000000),1), ((63837/500000),(256707/1000000)), ((20367/50000),(31657/55000)), ((906379/1000000),1)]
def cutGroup9 : List Cut := [⟨18,7,false,(246719/1000000)⟩, ⟨19,3,false,(797121/1000000)⟩, ⟨19,5,true,(375859/500000)⟩, ⟨20,4,false,(432097/500000)⟩, ⟨36,0,true,(63837/500000)⟩, ⟨37,11,true,(63837/500000)⟩, ⟨21,2,false,(21527/25000)⟩, ⟨22,4,false,(21527/25000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((128857/1000000),(30707/125000)), ((139601/1000000),(17431/100000)), ((390957/500000),(21527/25000)), ((375859/500000),(795037/1000000)), ((390957/500000),(21527/25000)), ((375859/500000),(795037/1000000)), ((121181/250000),(256401/500000)), ((220331/1000000),(246719/1000000)), ((138837/1000000),(38841/125000)), ((259717/500000),(709449/1000000)), ((826423/1000000),1), ((63837/500000),(256707/1000000)), ((20367/50000),(243253/500000)), ((906379/1000000),1)]
def cutGroup10 : List Cut := [⟨23,3,false,(795037/1000000)⟩, ⟨23,4,true,(390957/500000)⟩, ⟨23,12,false,(243253/500000)⟩, ⟨24,5,false,(795037/1000000)⟩, ⟨25,1,true,(69677/500000)⟩, ⟨38,2,true,(390957/500000)⟩, ⟨29,0,true,(128857/1000000)⟩, ⟨30,1,true,(139601/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((128857/1000000),(221561/1000000)), ((139601/1000000),(17431/100000)), ((390957/500000),(860389/1000000)), ((375859/500000),(795037/1000000)), ((793379/1000000),(21527/25000)), ((375859/500000),(197431/250000)), ((121181/250000),(256401/500000)), ((220331/1000000),(246719/1000000)), ((138837/1000000),(38841/125000)), ((259717/500000),(709449/1000000)), ((116781/125000),1), ((128901/1000000),(256707/1000000)), ((83761/200000),(243253/500000)), ((980479/1000000),1)]
def cutGroup11 : List Cut := [⟨2,0,false,(221561/1000000)⟩, ⟨2,12,true,(83761/200000)⟩, ⟨31,11,true,(128901/1000000)⟩, ⟨4,2,false,(860389/1000000)⟩, ⟨4,10,true,(116781/125000)⟩, ⟨5,4,true,(793379/1000000)⟩, ⟨5,5,false,(197431/250000)⟩, ⟨5,13,true,(980479/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((147697/1000000),(221561/1000000)), ((139601/1000000),(17431/100000)), ((835623/1000000),(860389/1000000)), ((375859/500000),(795037/1000000)), ((793379/1000000),(21527/25000)), ((752187/1000000),(197431/250000)), ((121181/250000),(25129/50000)), ((220331/1000000),(236721/1000000)), ((85559/500000),(38841/125000)), ((259717/500000),(709449/1000000)), ((116781/125000),1), ((65941/500000),(256707/1000000)), ((83761/200000),(243253/500000)), ((980479/1000000),1)]
def cutGroup12 : List Cut := [⟨39,0,true,(147697/1000000)⟩, ⟨40,11,true,(65941/500000)⟩, ⟨9,2,true,(835623/1000000)⟩, ⟨9,5,true,(752187/1000000)⟩, ⟨9,6,false,(25129/50000)⟩, ⟨9,7,false,(236721/1000000)⟩, ⟨11,8,true,(144853/1000000)⟩, ⟨33,8,true,(85559/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨33,9,true,(583779/1000000)⟩, ⟨35,8,true,(21381/100000)⟩, ⟨35,9,true,(603107/1000000)⟩, ⟨15,9,false,(5587/8000)⟩, ⟨16,0,false,(155683/1000000)⟩, ⟨16,7,true,(58187/250000)⟩, ⟨16,10,true,(955379/1000000)⟩, ⟨16,11,false,(69893/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  exact coordinate_false p hbox hs hstate56


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRpmppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmppmmmm
