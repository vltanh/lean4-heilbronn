module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpm

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpmm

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

open UpperSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-2991096464567/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((739610125561/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14844992681/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-26207321733/137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-800982629991/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((21410221413411/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1886745664347/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,7,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (5,7,3) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411891945741/627500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨478, false, (29616111/50200000)⟩, ⟨138, false, (4304675205903/6275000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (1730645130231/2761000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨39, false, (51901457781/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10485247909/12600200000)⟩, ⟨29, false, (140578031/251000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨34, true, (215608054259/627500000000)⟩, ⟨26, true, (48981023/504008000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (4304675205903/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((4304675205903/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2600931593/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2600931593/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23253/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23253/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (1730645130231/2761000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((1730645130231/2761000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2600931593/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2600931593/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411891945741/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411891945741/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51901457781/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51901457781/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10485247909/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10485247909/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (140578031/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((140578031/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (215608054259/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-215608054259/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (48981023/504008000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-48981023/504008000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.1
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 70, 56], ⟨24, true, (283183/1000000)⟩⟩, ⟨.polynomial 1, [11, 57, 35], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [10, 58, 32], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [11, 58, 53], ⟨479, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [78, 72, 77, 73, 19], ⟨37, true, (15559/125000)⟩⟩, ⟨.polynomial 5, [82, 62, 81, 66, 27], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [5, 57, 82, 60, 16], ⟨29, true, (103683/1000000)⟩⟩, ⟨.polynomial 7, [68, 59, 66, 65, 15], ⟨235, true, (29603/250000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (29603/250000)⟩, ⟨29, true, (103683/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (15559/125000)⟩, ⟨479, false, (100899/200000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (283183/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 58, 63, 59, 16], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [83, 52, 82, 56, 14], ⟨36, true, (35137/200000)⟩⟩, ⟨.polynomial 10, [4, 55, 70, 58, 11], ⟨234, true, (6779/62500)⟩⟩, ⟨.polynomial 11, [82, 67, 81, 68, 33], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [88, 45, 77, 69, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [61, 40, 52, 50, 15], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [69, 52, 64, 60, 10], ⟨237, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [3, 65, 40, 69, 47, 2, 12], ⟨147, true, (62113/500000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (62113/500000)⟩, ⟨237, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (131143/1000000)⟩, ⟨234, true, (6779/62500)⟩, ⟨36, true, (35137/200000)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 59, 72, 89, 86, 8, 21], ⟨26, true, (93641/500000)⟩⟩, ⟨.polynomial 17, [73, 59, 49, 9, 72, 60, 22], ⟨267, true, (98069/1000000)⟩⟩, ⟨.polynomial 18, [7, 44, 72, 61, 77, 54, 21], ⟨256, true, (12181/100000)⟩⟩, ⟨.polynomial 19, [74, 43, 69, 7, 73, 44, 17], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 20, [6, 2, 7, 52, 74, 45, 30], ⟨679, true, (96587/1000000)⟩⟩, ⟨.polynomial 21, [4, 91, 77], ⟨24, true, (186641/500000)⟩⟩, ⟨.polynomial 22, [12, 92, 69], ⟨34, true, (72337/200000)⟩⟩, ⟨.polynomial 23, [92, 89, 7], ⟨14, true, (155113/500000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (155113/500000)⟩, ⟨34, true, (72337/200000)⟩, ⟨24, true, (186641/500000)⟩, ⟨679, true, (96587/1000000)⟩, ⟨479, true, (18589/125000)⟩, ⟨256, true, (12181/100000)⟩, ⟨267, true, (98069/1000000)⟩, ⟨26, true, (93641/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 86, 4], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 25, [10, 75, 63], ⟨239, true, (288863/1000000)⟩⟩, ⟨.polynomial 26, [82, 7, 62], ⟨245, true, (30781/100000)⟩⟩, ⟨.polynomial 27, [83, 9, 59], ⟨247, true, (284069/1000000)⟩⟩, ⟨.polynomial 28, [4, 43], ⟨15, true, (111171/1000000)⟩⟩, ⟨.polynomial 29, [58, 38], ⟨248, true, (108049/1000000)⟩⟩, ⟨.polynomial 30, [76, 35], ⟨357, true, (30433/200000)⟩⟩, ⟨.polynomial 31, [20], ⟨123, true, (6779/62500)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (6779/62500)⟩, ⟨357, true, (30433/200000)⟩, ⟨248, true, (108049/1000000)⟩, ⟨15, true, (111171/1000000)⟩, ⟨247, true, (284069/1000000)⟩, ⟨245, true, (30781/100000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨49, true, (41839/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [3], ⟨13, true, (111171/1000000)⟩⟩, ⟨.polynomial 33, [81], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 34, [83], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [57, 91, 105, 18, 55, 49], ⟨16, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [58, 92, 106, 19, 55, 48], ⟨69, false, (678593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [59, 93, 107, 20, 113, 47], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [60, 94, 108, 21, 31, 46], ⟨269, false, (78281/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [61, 95, 109, 22, 6, 7, 43], ⟨136, false, (610619/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, false, (610619/1000000)⟩, ⟨269, false, (78281/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨69, false, (678593/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (111171/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨136, false, (610619/1000000)⟩, ⟨269, false, (78281/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨69, false, (678593/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (30433/200000)⟩, ⟨248, true, (108049/1000000)⟩, ⟨15, true, (111171/1000000)⟩, ⟨247, true, (284069/1000000)⟩, ⟨245, true, (30781/100000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨14, true, (155113/500000)⟩, ⟨34, true, (72337/200000)⟩, ⟨24, true, (186641/500000)⟩, ⟨679, true, (96587/1000000)⟩, ⟨256, true, (12181/100000)⟩, ⟨267, true, (98069/1000000)⟩, ⟨26, true, (93641/500000)⟩, ⟨147, true, (62113/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (6779/62500)⟩, ⟨36, true, (35137/200000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨37, true, (15559/125000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨39, false, (51901457781/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10485247909/12600200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 30, 31, 35, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 61, 62, 63, 65, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 96, 97, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 116, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [44, 69, 80, 20, 14, 70], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [45, 70, 81, 21, 14, 69], ⟨469, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [44, 64, 82, 27, 11, 62, 56], ⟨156, true, (32227/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 10, 81, 30, 78, 59, 50], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [44, 59, 76, 31, 85, 68, 56], ⟨457, true, (67497/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [44, 0, 83, 84, 49, 41], ⟨247, false, (14687/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [44, 56, 79, 86, 90, 30, 77], ⟨236, true, (94909/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [11, 53, 81, 83, 20, 29, 5], ⟨479, true, (6031/40000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (6031/40000)⟩, ⟨236, true, (94909/1000000)⟩, ⟨247, false, (14687/25000)⟩, ⟨457, true, (67497/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (32227/200000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [11, 25, 80, 82, 92, 1, 20], ⟨237, true, (15013/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [45, 62, 27, 78, 52, 48], ⟨56, false, (117201/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [45, 31, 36, 20, 76, 62, 57], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [5, 62, 30, 80, 77, 63, 0], ⟨569, true, (126617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [46, 4, 77, 22, 82, 35], ⟨127, true, (52569/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [46, 61, 0, 80, 6, 72, 71], ⟨367, true, (5691/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 60, 33, 1, 82, 36, 12], ⟨479, true, (40669/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [17, 61, 34, 2, 81, 62, 3], ⟨579, true, (126189/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (126189/1000000)⟩, ⟨479, true, (40669/200000)⟩, ⟨367, true, (5691/50000)⟩, ⟨127, true, (52569/500000)⟩, ⟨569, true, (126617/1000000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨56, false, (117201/200000)⟩, ⟨237, true, (15013/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨579, true, (126189/1000000)⟩, ⟨479, true, (40669/200000)⟩, ⟨367, true, (5691/50000)⟩, ⟨569, true, (126617/1000000)⟩, ⟨56, false, (117201/200000)⟩, ⟨237, true, (15013/125000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (32227/200000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (610619/1000000)⟩, ⟨269, false, (78281/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (108049/1000000)⟩, ⟨247, true, (284069/1000000)⟩, ⟨245, true, (30781/100000)⟩, ⟨34, true, (72337/200000)⟩, ⟨24, true, (186641/500000)⟩, ⟨679, true, (96587/1000000)⟩, ⟨267, true, (98069/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (6779/62500)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 4, 6, 7, 12, 13, 15, 16, 17, 18, 21, 22, 24, 26, 27, 31, 32, 33, 35, 39, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 90, 91, 93, 94, 95, 96, 98, 99, 100] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 19, 54, 20, 66, 61, 60], ⟨17, true, (120621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [27, 45, 49, 52, 18, 66], ⟨36, true, (179301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [28, 46, 50, 53, 7, 17, 57], ⟨267, true, (34157/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [29, 47, 51, 54, 49, 4, 3], ⟨679, true, (121703/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [13, 42, 6, 51, 56, 12], ⟨147, true, (63157/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [14, 43, 7, 52, 54, 12], ⟨157, true, (21203/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [29, 43, 47, 48, 28, 11, 64], ⟨236, true, (9971/100000)⟩⟩, ⟨.polynomial 35, [49, 3], ⟨249, true, (721553/1000000)⟩⟩]
def state7 : List Endpoint := [⟨249, true, (721553/1000000)⟩, ⟨236, true, (9971/100000)⟩, ⟨157, true, (21203/200000)⟩, ⟨147, true, (63157/500000)⟩, ⟨679, true, (121703/1000000)⟩, ⟨267, true, (34157/250000)⟩, ⟨36, true, (179301/1000000)⟩, ⟨17, true, (120621/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [6, 72, 59], ⟨34, true, (365301/1000000)⟩⟩, ⟨.polynomial 37, [72, 8, 4], ⟨14, true, (67987/200000)⟩⟩, ⟨.polynomial 38, [9, 69, 48], ⟨16, true, (306621/1000000)⟩⟩, ⟨.polynomial 39, [16, 65, 57], ⟨239, true, (38263/125000)⟩⟩, ⟨.polynomial 40, [68, 9, 54], ⟨247, true, (80657/250000)⟩⟩, ⟨.polynomial 3, [42, 67, 14], ⟨247, false, (11603/20000)⟩⟩, ⟨.polynomial 3, [43, 1, 68], ⟨479, false, (460867/1000000)⟩⟩, ⟨.polynomial 41, [70, 69, 15], ⟨259, true, (312189/1000000)⟩⟩]
def state8 : List Endpoint := [⟨259, true, (312189/1000000)⟩, ⟨479, false, (460867/1000000)⟩, ⟨247, false, (11603/20000)⟩, ⟨247, true, (80657/250000)⟩, ⟨239, true, (38263/125000)⟩, ⟨16, true, (306621/1000000)⟩, ⟨14, true, (67987/200000)⟩, ⟨34, true, (365301/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [67, 18, 58], ⟨347, true, (14991/50000)⟩⟩, ⟨.polynomial 43, [64, 19, 55], ⟨136, true, (14991/50000)⟩⟩, ⟨.polynomial 44, [65, 64, 24], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 4, [10, 81, 84, 82, 52], ⟨37, true, (127547/1000000)⟩⟩, ⟨.polynomial 6, [38, 41, 86, 12, 50], ⟨29, true, (23591/200000)⟩⟩, ⟨.polynomial 7, [43, 5, 9, 37, 50], ⟨235, true, (146131/1000000)⟩⟩, ⟨.polynomial 45, [80, 14, 10, 36, 49], ⟨234, true, (57147/500000)⟩⟩, ⟨.polynomial 8, [80, 77, 10, 44, 52], ⟨127, true, (54707/500000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (54707/500000)⟩, ⟨234, true, (57147/500000)⟩, ⟨235, true, (146131/1000000)⟩, ⟨29, true, (23591/200000)⟩, ⟨37, true, (127547/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (14991/50000)⟩, ⟨347, true, (14991/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [14, 80, 88, 81, 60], ⟨146, true, (34839/250000)⟩⟩, ⟨.polynomial 13, [77, 64, 6, 70, 37], ⟨149, true, (14069/100000)⟩⟩, ⟨.polynomial 14, [13, 72, 80, 9, 11], ⟨237, true, (62803/500000)⟩⟩, ⟨.polynomial 46, [6, 1, 87, 19, 59], ⟨129, true, (10137/100000)⟩⟩, ⟨.polynomial 47, [67, 91, 2, 90, 71, 27, 41], ⟨79, true, (53841/500000)⟩⟩, ⟨.polynomial 15, [4, 83, 67, 21, 71, 1, 39], ⟨147, true, (142901/1000000)⟩⟩, ⟨.polynomial 16, [48, 78, 86, 95, 94, 8, 56], ⟨26, true, (210843/1000000)⟩⟩, ⟨.polynomial 18, [8, 34, 23, 79, 19, 75, 55], ⟨256, true, (33319/250000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (33319/250000)⟩, ⟨26, true, (210843/1000000)⟩, ⟨147, true, (142901/1000000)⟩, ⟨79, true, (53841/500000)⟩, ⟨129, true, (10137/100000)⟩, ⟨237, true, (62803/500000)⟩, ⟨149, true, (14069/100000)⟩, ⟨146, true, (34839/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [1, 96, 88], ⟨24, true, (396843/1000000)⟩⟩, ⟨.polynomial 24, [96, 4, 34], ⟨49, true, (404027/1000000)⟩⟩, ⟨.polynomial 25, [7, 88, 80], ⟨239, true, (155803/500000)⟩⟩, ⟨.polynomial 26, [91, 3, 79], ⟨245, true, (79819/250000)⟩⟩, ⟨.polynomial 48, [61, 83, 6], ⟨347, false, (320297/500000)⟩⟩, ⟨.polynomial 49, [26, 41], ⟨15, true, (130979/1000000)⟩⟩, ⟨.polynomial 29, [78, 24], ⟨248, true, (120777/1000000)⟩⟩, ⟨.polynomial 30, [22, 65], ⟨357, true, (511/3125)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (511/3125)⟩, ⟨248, true, (120777/1000000)⟩, ⟨15, true, (130979/1000000)⟩, ⟨347, false, (320297/500000)⟩, ⟨245, true, (79819/250000)⟩, ⟨239, true, (155803/500000)⟩, ⟨49, true, (404027/1000000)⟩, ⟨24, true, (396843/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨357, true, (511/3125)⟩, ⟨248, true, (120777/1000000)⟩, ⟨15, true, (130979/1000000)⟩, ⟨347, false, (320297/500000)⟩, ⟨245, true, (79819/250000)⟩, ⟨239, true, (155803/500000)⟩, ⟨49, true, (404027/1000000)⟩, ⟨24, true, (396843/1000000)⟩, ⟨256, true, (33319/250000)⟩, ⟨26, true, (210843/1000000)⟩, ⟨147, true, (142901/1000000)⟩, ⟨129, true, (10137/100000)⟩, ⟨149, true, (14069/100000)⟩, ⟨127, true, (54707/500000)⟩, ⟨234, true, (57147/500000)⟩, ⟨29, true, (23591/200000)⟩, ⟨37, true, (127547/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (14991/50000)⟩, ⟨347, true, (14991/50000)⟩, ⟨259, true, (312189/1000000)⟩, ⟨247, false, (11603/20000)⟩, ⟨247, true, (80657/250000)⟩, ⟨16, true, (306621/1000000)⟩, ⟨249, true, (721553/1000000)⟩, ⟨236, true, (9971/100000)⟩, ⟨157, true, (21203/200000)⟩, ⟨679, true, (121703/1000000)⟩, ⟨267, true, (34157/250000)⟩, ⟨479, true, (40669/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 36, 37, 41, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [14], ⟨123, true, (57147/500000)⟩⟩, ⟨.polynomial 32, [3], ⟨13, true, (130979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [47, 67, 74, 11, 17, 40], ⟨269, false, (156081/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [48, 68, 75, 12, 1, 2, 37], ⟨136, false, (151791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [49, 69, 76, 13, 10, 28], ⟨469, true, (37927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 5, 75, 21, 74, 22, 53], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [46, 59, 14, 71, 50, 48], ⟨56, false, (292709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 17, 20, 29, 27, 59, 55], ⟨579, true, (25747/200000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (25747/200000)⟩, ⟨56, false, (292709/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨469, true, (37927/250000)⟩, ⟨136, false, (151791/250000)⟩, ⟨269, false, (156081/250000)⟩, ⟨13, true, (130979/1000000)⟩, ⟨123, true, (57147/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [29, 59, 36, 73, 28, 60, 0], ⟨569, true, (26773/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [47, 38, 72, 31, 23, 14], ⟨237, true, (5073/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [48, 39, 73, 32, 76, 21], ⟨127, true, (110949/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [48, 37, 0, 75, 36, 68, 29], ⟨367, true, (116763/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [42, 59, 40, 1, 36, 24, 7], ⟨479, true, (228699/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 60, 41, 2, 33, 61, 4], ⟨579, true, (66349/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 41, 77, 42, 88, 37, 83], ⟨17, true, (124821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [50, 68, 72, 75, 5, 37, 79], ⟨267, true, (145683/1000000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (145683/1000000)⟩, ⟨17, true, (124821/1000000)⟩, ⟨579, true, (66349/500000)⟩, ⟨479, true, (228699/1000000)⟩, ⟨367, true, (116763/1000000)⟩, ⟨127, true, (110949/1000000)⟩, ⟨237, true, (5073/40000)⟩, ⟨569, true, (26773/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [51, 69, 73, 76, 71, 3, 2], ⟨679, true, (64037/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [51, 27, 73, 36, 92, 24, 91], ⟨27, true, (125239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [21, 69, 6, 78, 76, 72, 44], ⟨156, true, (171473/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 66, 7, 75, 77, 0], ⟨157, true, (54101/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [52, 66, 70, 71, 34, 10, 87], ⟨236, true, (12711/125000)⟩⟩, ⟨.polynomial 35, [72, 4], ⟨249, true, (181981/250000)⟩⟩, ⟨.polynomial 37, [93, 7, 32], ⟨14, true, (180361/500000)⟩⟩, ⟨.polynomial 38, [8, 91, 70], ⟨16, true, (310821/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (310821/1000000)⟩, ⟨14, true, (180361/500000)⟩, ⟨249, true, (181981/250000)⟩, ⟨236, true, (12711/125000)⟩, ⟨157, true, (54101/500000)⟩, ⟨156, true, (171473/1000000)⟩, ⟨27, true, (125239/1000000)⟩, ⟨679, true, (64037/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨16, true, (310821/1000000)⟩, ⟨14, true, (180361/500000)⟩, ⟨249, true, (181981/250000)⟩, ⟨236, true, (12711/125000)⟩, ⟨157, true, (54101/500000)⟩, ⟨27, true, (125239/1000000)⟩, ⟨679, true, (64037/500000)⟩, ⟨267, true, (145683/1000000)⟩, ⟨17, true, (124821/1000000)⟩, ⟨579, true, (66349/500000)⟩, ⟨479, true, (228699/1000000)⟩, ⟨367, true, (116763/1000000)⟩, ⟨237, true, (5073/40000)⟩, ⟨569, true, (26773/200000)⟩, ⟨56, false, (292709/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨269, false, (156081/250000)⟩, ⟨123, true, (57147/500000)⟩, ⟨248, true, (120777/1000000)⟩, ⟨245, true, (79819/250000)⟩, ⟨24, true, (396843/1000000)⟩, ⟨147, true, (142901/1000000)⟩, ⟨129, true, (10137/100000)⟩, ⟨149, true, (14069/100000)⟩, ⟨234, true, (57147/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 23, 25, 28, 31, 34, 35, 36, 38, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [12, 53, 45], ⟨239, true, (12513/40000)⟩⟩, ⟨.polynomial 40, [56, 8, 43], ⟨247, true, (331683/1000000)⟩⟩, ⟨.polynomial 3, [34, 55, 12], ⟨247, false, (138699/250000)⟩⟩, ⟨.polynomial 3, [35, 1, 56], ⟨479, false, (112953/250000)⟩⟩, ⟨.polynomial 41, [58, 57, 13], ⟨259, true, (159349/500000)⟩⟩, ⟨.polynomial 42, [55, 16, 47], ⟨347, true, (302763/1000000)⟩⟩, ⟨.polynomial 43, [52, 17, 44], ⟨136, true, (302763/1000000)⟩⟩, ⟨.polynomial 44, [53, 52, 22], ⟨139, true, (300829/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (300829/1000000)⟩, ⟨136, true, (302763/1000000)⟩, ⟨347, true, (302763/1000000)⟩, ⟨259, true, (159349/500000)⟩, ⟨479, false, (112953/250000)⟩, ⟨247, false, (138699/250000)⟩, ⟨247, true, (331683/1000000)⟩, ⟨239, true, (12513/40000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [28, 30, 72, 10, 41], ⟨29, true, (30783/250000)⟩⟩, ⟨.polynomial 7, [33, 4, 8, 28, 41], ⟨235, true, (155509/1000000)⟩⟩, ⟨.polynomial 45, [67, 12, 9, 28, 40], ⟨234, true, (120341/1000000)⟩⟩, ⟨.polynomial 11, [12, 66, 73, 67, 47], ⟨146, true, (71079/500000)⟩⟩, ⟨.polynomial 50, [1, 0, 67, 63, 45], ⟨346, true, (46577/500000)⟩⟩, ⟨.polynomial 51, [68, 23, 15, 55, 10], ⟨469, true, (160357/1000000)⟩⟩, ⟨.polynomial 52, [66, 37, 65, 57, 42], ⟨145, true, (125707/1000000)⟩⟩, ⟨.polynomial 13, [66, 54, 7, 0, 41], ⟨149, true, (141967/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (141967/1000000)⟩, ⟨145, true, (125707/1000000)⟩, ⟨469, true, (160357/1000000)⟩, ⟨346, true, (46577/500000)⟩, ⟨146, true, (71079/500000)⟩, ⟨234, true, (120341/1000000)⟩, ⟨235, true, (155509/1000000)⟩, ⟨29, true, (30783/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [14, 61, 69, 10, 12], ⟨237, true, (4081/31250)⟩⟩, ⟨.polynomial 53, [15, 32, 70, 38, 13], ⟨127, true, (7107/62500)⟩⟩, ⟨.polynomial 46, [9, 2, 77, 20, 52], ⟨129, true, (2579/25000)⟩⟩, ⟨.polynomial 54, [8, 27, 70, 24, 36, 80, 52], ⟨37, true, (128427/1000000)⟩⟩, ⟨.polynomial 15, [8, 73, 58, 22, 62, 1, 36], ⟨147, true, (5799/40000)⟩⟩, ⟨.polynomial 16, [41, 68, 76, 84, 83, 11, 50], ⟨26, true, (21743/100000)⟩⟩, ⟨.polynomial 18, [11, 35, 24, 69, 21, 66, 50], ⟨256, true, (68367/500000)⟩⟩, ⟨.polynomial 21, [1, 85, 78], ⟨24, true, (40343/100000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (40343/100000)⟩, ⟨256, true, (68367/500000)⟩, ⟨26, true, (21743/100000)⟩, ⟨147, true, (5799/40000)⟩, ⟨37, true, (128427/1000000)⟩, ⟨129, true, (2579/25000)⟩, ⟨127, true, (7107/62500)⟩, ⟨237, true, (4081/31250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 23, [85, 32, 3], ⟨14, true, (90699/250000)⟩⟩, ⟨.polynomial 25, [8, 78, 70], ⟨239, true, (19787/62500)⟩⟩, ⟨.polynomial 26, [81, 3, 70], ⟨245, true, (161367/500000)⟩⟩, ⟨.polynomial 55, [82, 59, 13], ⟨269, false, (311569/500000)⟩⟩, ⟨.polynomial 56, [10, 35, 66], ⟨126, true, (70479/200000)⟩⟩, ⟨.polynomial 57, [16, 76, 73], ⟨345, true, (139577/500000)⟩⟩, ⟨.polynomial 58, [17, 41, 72], ⟨347, true, (302917/1000000)⟩⟩, ⟨.polynomial 49, [31, 45], ⟨15, true, (132951/1000000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (132951/1000000)⟩, ⟨347, true, (302917/1000000)⟩, ⟨345, true, (139577/500000)⟩, ⟨126, true, (70479/200000)⟩, ⟨269, false, (311569/500000)⟩, ⟨245, true, (161367/500000)⟩, ⟨239, true, (19787/62500)⟩, ⟨14, true, (90699/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 29, [72, 29], ⟨248, true, (31923/250000)⟩⟩, ⟨.polynomial 30, [2, 62], ⟨357, true, (165209/1000000)⟩⟩, ⟨.polynomial 31, [23], ⟨123, true, (120341/1000000)⟩⟩, ⟨.polynomial 32, [3], ⟨13, true, (132951/1000000)⟩⟩, ⟨.polynomial 33, [21], ⟨134, false, (874293/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨135, false, (360423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 93, 100, 16, 2, 3, 1], ⟨136, false, (24179/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 94, 101, 17, 14, 95], ⟨146, true, (142437/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (142437/1000000)⟩, ⟨136, false, (24179/40000)⟩, ⟨135, false, (360423/500000)⟩, ⟨134, false, (874293/1000000)⟩, ⟨13, true, (132951/1000000)⟩, ⟨123, true, (120341/1000000)⟩, ⟨357, true, (165209/1000000)⟩, ⟨248, true, (31923/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨146, true, (142437/1000000)⟩, ⟨136, false, (24179/40000)⟩, ⟨135, false, (360423/500000)⟩, ⟨134, false, (874293/1000000)⟩, ⟨357, true, (165209/1000000)⟩, ⟨248, true, (31923/250000)⟩, ⟨347, true, (302917/1000000)⟩, ⟨126, true, (70479/200000)⟩, ⟨269, false, (311569/500000)⟩, ⟨245, true, (161367/500000)⟩, ⟨239, true, (19787/62500)⟩, ⟨24, true, (40343/100000)⟩, ⟨147, true, (5799/40000)⟩, ⟨37, true, (128427/1000000)⟩, ⟨129, true, (2579/25000)⟩, ⟨127, true, (7107/62500)⟩, ⟨149, true, (141967/1000000)⟩, ⟨145, true, (125707/1000000)⟩, ⟨469, true, (160357/1000000)⟩, ⟨234, true, (120341/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (302763/1000000)⟩, ⟨259, true, (159349/500000)⟩, ⟨247, false, (138699/250000)⟩, ⟨247, true, (331683/1000000)⟩, ⟨16, true, (310821/1000000)⟩, ⟨249, true, (181981/250000)⟩, ⟨236, true, (12711/125000)⟩, ⟨157, true, (54101/500000)⟩, ⟨679, true, (64037/500000)⟩, ⟨267, true, (145683/1000000)⟩, ⟨579, true, (66349/500000)⟩, ⟨479, true, (228699/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26747/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 6, 7, 9, 11, 12, 13, 14, 16, 19, 20, 21, 22, 24, 25, 26, 29, 32, 33, 35, 37, 38, 40, 42, 43, 44, 46, 47, 49, 50, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 4, 65, 13, 64, 20, 46], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [41, 1, 8, 61, 20, 58], ⟨346, true, (11649/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [25, 51, 32, 62, 24, 52, 33], ⟨569, true, (8593/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [42, 35, 61, 27, 22, 13], ⟨237, true, (132573/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 32, 19, 63, 31, 58, 25], ⟨367, true, (58681/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [38, 50, 35, 20, 31, 21, 23], ⟨479, true, (46423/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [39, 51, 36, 21, 28, 52, 3], ⟨579, true, (134499/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [15, 36, 65, 37, 76, 32, 71], ⟨17, true, (31377/250000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (31377/250000)⟩, ⟨579, true, (134499/1000000)⟩, ⟨479, true, (46423/200000)⟩, ⟨367, true, (58681/500000)⟩, ⟨237, true, (132573/1000000)⟩, ⟨569, true, (8593/62500)⟩, ⟨346, true, (11649/125000)⟩, ⟨179, true, (115051/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 59, 62, 6, 4, 32, 67], ⟨267, true, (37161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [45, 60, 63, 7, 61, 3, 2], ⟨679, true, (25827/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [13, 22, 63, 16, 13], ⟨347, false, (318159/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 60, 6, 9, 66, 28, 39], ⟨156, true, (173799/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 57, 7, 65, 67, 0], ⟨157, true, (109041/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [47, 57, 61, 62, 32, 9, 75], ⟨236, true, (25887/250000)⟩⟩, ⟨.polynomial 35, [63, 4], ⟨249, true, (145797/200000)⟩⟩, ⟨.polynomial 37, [81, 7, 27], ⟨14, true, (363483/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (363483/1000000)⟩, ⟨249, true, (145797/200000)⟩, ⟨236, true, (25887/250000)⟩, ⟨157, true, (109041/1000000)⟩, ⟨156, true, (173799/1000000)⟩, ⟨347, false, (318159/500000)⟩, ⟨679, true, (25827/200000)⟩, ⟨267, true, (37161/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [8, 79, 61], ⟨16, true, (77877/250000)⟩⟩, ⟨.polynomial 39, [13, 75, 69], ⟨239, true, (318573/1000000)⟩⟩, ⟨.polynomial 40, [78, 9, 67], ⟨247, true, (83661/250000)⟩⟩, ⟨.polynomial 3, [58, 77, 13], ⟨247, false, (27569/50000)⟩⟩, ⟨.polynomial 3, [59, 1, 78], ⟨479, false, (448851/1000000)⟩⟩, ⟨.polynomial 41, [80, 79, 14], ⟨259, true, (320499/1000000)⟩⟩, ⟨.polynomial 59, [20, 76, 73], ⟨345, true, (34899/125000)⟩⟩, ⟨.polynomial 42, [21, 18, 72], ⟨347, true, (151777/500000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (151777/500000)⟩, ⟨345, true, (34899/125000)⟩, ⟨259, true, (320499/1000000)⟩, ⟨479, false, (448851/1000000)⟩, ⟨247, false, (27569/50000)⟩, ⟨247, true, (83661/250000)⟩, ⟨239, true, (318573/1000000)⟩, ⟨16, true, (77877/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (151777/500000)⟩, ⟨345, true, (34899/125000)⟩, ⟨259, true, (320499/1000000)⟩, ⟨479, false, (448851/1000000)⟩, ⟨247, false, (27569/50000)⟩, ⟨247, true, (83661/250000)⟩, ⟨239, true, (318573/1000000)⟩, ⟨16, true, (77877/250000)⟩, ⟨14, true, (363483/1000000)⟩, ⟨249, true, (145797/200000)⟩, ⟨236, true, (25887/250000)⟩, ⟨157, true, (109041/1000000)⟩, ⟨679, true, (25827/200000)⟩, ⟨267, true, (37161/250000)⟩, ⟨17, true, (31377/250000)⟩, ⟨579, true, (134499/1000000)⟩, ⟨479, true, (46423/200000)⟩, ⟨367, true, (58681/500000)⟩, ⟨569, true, (8593/62500)⟩, ⟨179, true, (115051/1000000)⟩, ⟨135, false, (360423/500000)⟩, ⟨248, true, (31923/250000)⟩, ⟨269, false, (311569/500000)⟩, ⟨245, true, (161367/500000)⟩, ⟨24, true, (40343/100000)⟩, ⟨147, true, (5799/40000)⟩, ⟨129, true, (2579/25000)⟩, ⟨149, true, (141967/1000000)⟩, ⟨234, true, (120341/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 23, 26, 29, 32, 33, 35, 36, 38, 40, 43, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [46, 17, 39], ⟨136, true, (151681/500000)⟩⟩, ⟨.polynomial 44, [47, 46, 20], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 6, [26, 28, 63, 11, 37], ⟨29, true, (12483/100000)⟩⟩, ⟨.polynomial 7, [31, 5, 9, 26, 37], ⟨235, true, (32261/200000)⟩⟩, ⟨.polynomial 60, [32, 54, 10, 9, 38], ⟨237, true, (134399/1000000)⟩⟩, ⟨.polynomial 45, [59, 14, 11, 26, 37], ⟨234, true, (123759/1000000)⟩⟩, ⟨.polynomial 11, [14, 58, 65, 59, 44], ⟨146, true, (14253/100000)⟩⟩, ⟨.polynomial 50, [1, 0, 59, 56, 42], ⟨346, true, (93761/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (93761/1000000)⟩, ⟨146, true, (14253/100000)⟩, ⟨234, true, (123759/1000000)⟩, ⟨237, true, (134399/1000000)⟩, ⟨235, true, (32261/200000)⟩, ⟨29, true, (12483/100000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨136, true, (151681/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [60, 24, 17, 50, 12], ⟨469, true, (81053/500000)⟩⟩, ⟨.polynomial 52, [10, 36, 58, 52, 39], ⟨145, true, (31543/250000)⟩⟩, ⟨.polynomial 13, [59, 50, 8, 0, 30], ⟨149, true, (14223/100000)⟩⟩, ⟨.polynomial 53, [16, 30, 61, 36, 14], ⟨127, true, (23163/200000)⟩⟩, ⟨.polynomial 46, [9, 1, 68, 21, 48], ⟨129, true, (103611/1000000)⟩⟩, ⟨.polynomial 15, [6, 63, 52, 22, 55, 0, 35], ⟨147, true, (36383/250000)⟩⟩, ⟨.polynomial 16, [38, 61, 66, 74, 73, 10, 45], ⟨26, true, (109953/500000)⟩⟩, ⟨.polynomial 61, [39, 61, 23, 10, 76, 15, 50], ⟨37, true, (130749/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (130749/1000000)⟩, ⟨26, true, (109953/500000)⟩, ⟨147, true, (36383/250000)⟩, ⟨129, true, (103611/1000000)⟩, ⟨127, true, (23163/200000)⟩, ⟨149, true, (14223/100000)⟩, ⟨145, true, (31543/250000)⟩, ⟨469, true, (81053/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [10, 34, 25, 63, 22, 60, 46], ⟨256, true, (69299/500000)⟩⟩, ⟨.polynomial 21, [2, 76, 69], ⟨24, true, (202953/500000)⟩⟩, ⟨.polynomial 23, [76, 32, 4], ⟨14, true, (9101/25000)⟩⟩, ⟨.polynomial 25, [14, 69, 64], ⟨239, true, (320399/1000000)⟩⟩, ⟨.polynomial 26, [72, 3, 64], ⟨245, true, (162299/500000)⟩⟩, ⟨.polynomial 55, [73, 55, 12], ⟨269, false, (621389/1000000)⟩⟩, ⟨.polynomial 56, [10, 35, 61], ⟨126, true, (357459/1000000)⟩⟩, ⟨.polynomial 57, [15, 70, 67], ⟨345, true, (279761/1000000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (279761/1000000)⟩, ⟨126, true, (357459/1000000)⟩, ⟨269, false, (621389/1000000)⟩, ⟨245, true, (162299/500000)⟩, ⟨239, true, (320399/1000000)⟩, ⟨14, true, (9101/25000)⟩, ⟨24, true, (202953/500000)⟩, ⟨256, true, (69299/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [16, 41, 66], ⟨347, true, (304123/1000000)⟩⟩, ⟨.polynomial 29, [66, 29], ⟨248, true, (128623/1000000)⟩⟩, ⟨.polynomial 30, [1, 57], ⟨357, true, (165867/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨135, false, (720239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 80, 87, 13, 9, 81], ⟨146, true, (28521/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 86, 13, 85, 27, 69], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [65, 1, 7, 82, 24, 79], ⟨346, true, (23443/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [35, 73, 44, 83, 33, 74, 46], ⟨569, true, (138371/1000000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (138371/1000000)⟩, ⟨346, true, (23443/250000)⟩, ⟨179, true, (4603/40000)⟩, ⟨146, true, (28521/200000)⟩, ⟨135, false, (720239/1000000)⟩, ⟨357, true, (165867/1000000)⟩, ⟨248, true, (128623/1000000)⟩, ⟨347, true, (304123/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨569, true, (138371/1000000)⟩, ⟨346, true, (23443/250000)⟩, ⟨179, true, (4603/40000)⟩, ⟨135, false, (720239/1000000)⟩, ⟨248, true, (128623/1000000)⟩, ⟨269, false, (621389/1000000)⟩, ⟨245, true, (162299/500000)⟩, ⟨239, true, (320399/1000000)⟩, ⟨24, true, (202953/500000)⟩, ⟨147, true, (36383/250000)⟩, ⟨129, true, (103611/1000000)⟩, ⟨127, true, (23163/200000)⟩, ⟨149, true, (14223/100000)⟩, ⟨469, true, (81053/500000)⟩, ⟨234, true, (123759/1000000)⟩, ⟨136, true, (151681/500000)⟩, ⟨259, true, (320499/1000000)⟩, ⟨247, true, (83661/250000)⟩, ⟨16, true, (77877/250000)⟩, ⟨249, true, (145797/200000)⟩, ⟨236, true, (25887/250000)⟩, ⟨157, true, (109041/1000000)⟩, ⟨679, true, (25827/200000)⟩, ⟨267, true, (37161/250000)⟩, ⟨479, true, (46423/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 6, 10, 11, 12, 14, 18, 19, 20, 21, 23, 26, 31, 34, 37, 39, 41, 42, 43, 44, 45, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [30, 24, 46, 17, 14, 7], ⟨237, true, (135459/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [30, 22, 12, 48, 21, 44, 16], ⟨367, true, (117679/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [27, 37, 25, 13, 21, 14, 15], ⟨479, true, (3638/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [28, 38, 26, 14, 19, 39, 3], ⟨579, true, (67539/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 26, 50, 27, 61, 22, 56], ⟨17, true, (62851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 45, 48, 6, 4, 22, 52], ⟨267, true, (149813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [33, 46, 49, 7, 47, 3, 2], ⟨679, true, (129447/1000000)⟩⟩, ⟨.polynomial 35, [45, 0], ⟨249, true, (729297/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (729297/1000000)⟩, ⟨679, true, (129447/1000000)⟩, ⟨267, true, (149813/1000000)⟩, ⟨17, true, (62851/500000)⟩, ⟨579, true, (67539/500000)⟩, ⟨479, true, (3638/15625)⟩, ⟨367, true, (117679/1000000)⟩, ⟨237, true, (135459/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [62, 3, 17], ⟨14, true, (182117/500000)⟩⟩, ⟨.polynomial 38, [4, 60, 44], ⟨16, true, (155851/500000)⟩⟩, ⟨.polynomial 39, [9, 56, 51], ⟨239, true, (321459/1000000)⟩⟩, ⟨.polynomial 40, [59, 5, 49], ⟨247, true, (335813/1000000)⟩⟩, ⟨.polynomial 3, [42, 58, 9], ⟨247, false, (550663/1000000)⟩⟩, ⟨.polynomial 3, [43, 1, 59], ⟨479, false, (223841/500000)⟩⟩, ⟨.polynomial 41, [61, 60, 10], ⟨259, true, (160539/500000)⟩⟩, ⟨.polynomial 59, [16, 58, 55], ⟨345, true, (69943/250000)⟩⟩]
def state28 : List Endpoint := [⟨345, true, (69943/250000)⟩, ⟨259, true, (160539/500000)⟩, ⟨479, false, (223841/500000)⟩, ⟨247, false, (550663/1000000)⟩, ⟨247, true, (335813/1000000)⟩, ⟨239, true, (321459/1000000)⟩, ⟨16, true, (155851/500000)⟩, ⟨14, true, (182117/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [17, 14, 54], ⟨347, true, (304451/1000000)⟩⟩, ⟨.polynomial 44, [59, 58, 19], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 6, [26, 28, 75, 10, 49], ⟨29, true, (31341/250000)⟩⟩, ⟨.polynomial 7, [33, 4, 8, 25, 49], ⟨235, true, (164383/1000000)⟩⟩, ⟨.polynomial 60, [34, 66, 9, 8, 50], ⟨237, true, (34073/250000)⟩⟩, ⟨.polynomial 45, [71, 13, 10, 25, 49], ⟨234, true, (62277/500000)⟩⟩, ⟨.polynomial 11, [13, 70, 77, 71, 56], ⟨146, true, (142631/1000000)⟩⟩, ⟨.polynomial 50, [1, 0, 71, 68, 54], ⟨346, true, (18781/200000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (18781/200000)⟩, ⟨146, true, (142631/1000000)⟩, ⟨234, true, (62277/500000)⟩, ⟨237, true, (34073/250000)⟩, ⟨235, true, (164383/1000000)⟩, ⟨29, true, (31341/250000)⟩, ⟨139, true, (12043/40000)⟩, ⟨347, true, (304451/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [72, 21, 16, 62, 11], ⟨469, true, (162491/1000000)⟩⟩, ⟨.polynomial 52, [9, 37, 70, 64, 51], ⟨145, true, (126361/1000000)⟩⟩, ⟨.polynomial 13, [71, 62, 8, 0, 29], ⟨149, true, (142433/1000000)⟩⟩, ⟨.polynomial 53, [15, 29, 73, 36, 13], ⟨127, true, (116551/1000000)⟩⟩, ⟨.polynomial 46, [9, 1, 80, 20, 60], ⟨129, true, (103769/1000000)⟩⟩, ⟨.polynomial 15, [6, 75, 64, 21, 67, 0, 34], ⟨147, true, (146027/1000000)⟩⟩, ⟨.polynomial 16, [38, 73, 78, 86, 85, 10, 57], ⟨26, true, (221017/1000000)⟩⟩, ⟨.polynomial 61, [39, 73, 22, 10, 88, 14, 62], ⟨37, true, (132009/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (132009/1000000)⟩, ⟨26, true, (221017/1000000)⟩, ⟨147, true, (146027/1000000)⟩, ⟨129, true, (103769/1000000)⟩, ⟨127, true, (116551/1000000)⟩, ⟨149, true, (142433/1000000)⟩, ⟨145, true, (126361/1000000)⟩, ⟨469, true, (162491/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (132009/1000000)⟩, ⟨26, true, (221017/1000000)⟩, ⟨147, true, (146027/1000000)⟩, ⟨129, true, (103769/1000000)⟩, ⟨127, true, (116551/1000000)⟩, ⟨149, true, (142433/1000000)⟩, ⟨469, true, (162491/1000000)⟩, ⟨346, true, (18781/200000)⟩, ⟨234, true, (62277/500000)⟩, ⟨237, true, (34073/250000)⟩, ⟨139, true, (12043/40000)⟩, ⟨259, true, (160539/500000)⟩, ⟨247, false, (550663/1000000)⟩, ⟨247, true, (335813/1000000)⟩, ⟨239, true, (321459/1000000)⟩, ⟨16, true, (155851/500000)⟩, ⟨249, true, (729297/1000000)⟩, ⟨679, true, (129447/1000000)⟩, ⟨267, true, (149813/1000000)⟩, ⟨17, true, (62851/500000)⟩, ⟨579, true, (67539/500000)⟩, ⟨479, true, (3638/15625)⟩, ⟨367, true, (117679/1000000)⟩, ⟨569, true, (138371/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [8, 23, 16, 41, 14, 38, 25], ⟨256, true, (17403/125000)⟩⟩, ⟨.polynomial 21, [2, 54, 47], ⟨24, true, (407017/1000000)⟩⟩, ⟨.polynomial 23, [54, 21, 4], ⟨14, true, (364729/1000000)⟩⟩, ⟨.polynomial 25, [12, 47, 42], ⟨239, true, (80573/250000)⟩⟩, ⟨.polynomial 26, [50, 3, 42], ⟨245, true, (40653/125000)⟩⟩, ⟨.polynomial 55, [51, 33, 11], ⟨269, false, (155251/250000)⟩⟩, ⟨.polynomial 56, [10, 24, 39], ⟨126, true, (89841/250000)⟩⟩, ⟨.polynomial 57, [14, 48, 45], ⟨345, true, (55981/200000)⟩⟩]
def state31 : List Endpoint := [⟨345, true, (55981/200000)⟩, ⟨126, true, (89841/250000)⟩, ⟨269, false, (155251/250000)⟩, ⟨245, true, (40653/125000)⟩, ⟨239, true, (80573/250000)⟩, ⟨14, true, (364729/1000000)⟩, ⟨24, true, (407017/1000000)⟩, ⟨256, true, (17403/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [15, 30, 44], ⟨347, true, (38073/125000)⟩⟩, ⟨.polynomial 29, [44, 21], ⟨248, true, (128819/1000000)⟩⟩, ⟨.polynomial 30, [1, 36], ⟨357, true, (83059/500000)⟩⟩, ⟨.polynomial 34, [3], ⟨135, false, (144019/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [44, 58, 65, 13, 9, 59], ⟨146, true, (71349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 2, 64, 13, 63, 23, 47], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [43, 1, 7, 60, 22, 57], ⟨346, true, (46957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 51, 33, 61, 26, 52, 35], ⟨569, true, (1109/8000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (1109/8000)⟩, ⟨346, true, (46957/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨146, true, (71349/500000)⟩, ⟨135, false, (144019/200000)⟩, ⟨357, true, (83059/500000)⟩, ⟨248, true, (128819/1000000)⟩, ⟨347, true, (38073/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [44, 37, 60, 29, 24, 12], ⟨237, true, (17087/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [41, 50, 35, 21, 33, 22, 23], ⟨479, true, (58277/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [42, 51, 36, 22, 29, 52, 2], ⟨579, true, (4227/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 36, 63, 37, 74, 34, 69], ⟨17, true, (15719/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [46, 58, 61, 5, 3, 33, 65], ⟨267, true, (75147/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [47, 59, 62, 6, 60, 3, 2], ⟨679, true, (8097/62500)⟩⟩, ⟨.polynomial 35, [58, 0], ⟨249, true, (364701/500000)⟩⟩, ⟨.polynomial 37, [75, 3, 25], ⟨14, true, (364779/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (364779/1000000)⟩, ⟨249, true, (364701/500000)⟩, ⟨679, true, (8097/62500)⟩, ⟨267, true, (75147/500000)⟩, ⟨17, true, (15719/125000)⟩, ⟨579, true, (4227/31250)⟩, ⟨479, true, (58277/250000)⟩, ⟨237, true, (17087/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [4, 73, 57], ⟨16, true, (38969/125000)⟩⟩, ⟨.polynomial 39, [8, 69, 64], ⟨239, true, (40337/125000)⟩⟩, ⟨.polynomial 40, [72, 5, 62], ⟨247, true, (168147/500000)⟩⟩, ⟨.polynomial 3, [55, 71, 9], ⟨247, false, (550387/1000000)⟩⟩, ⟨.polynomial 3, [56, 1, 72], ⟨479, false, (447201/1000000)⟩⟩, ⟨.polynomial 41, [74, 73, 10], ⟨259, true, (20079/62500)⟩⟩, ⟨.polynomial 44, [70, 69, 16], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 6, [29, 34, 86, 8, 60], ⟨29, true, (6279/50000)⟩⟩]
def state34 : List Endpoint := [⟨29, true, (6279/50000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨259, true, (20079/62500)⟩, ⟨479, false, (447201/1000000)⟩, ⟨247, false, (550387/1000000)⟩, ⟨247, true, (168147/500000)⟩, ⟨239, true, (40337/125000)⟩, ⟨16, true, (38969/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨29, true, (6279/50000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨259, true, (20079/62500)⟩, ⟨479, false, (447201/1000000)⟩, ⟨247, false, (550387/1000000)⟩, ⟨247, true, (168147/500000)⟩, ⟨239, true, (40337/125000)⟩, ⟨16, true, (38969/125000)⟩, ⟨14, true, (364779/1000000)⟩, ⟨249, true, (364701/500000)⟩, ⟨679, true, (8097/62500)⟩, ⟨267, true, (75147/500000)⟩, ⟨17, true, (15719/125000)⟩, ⟨579, true, (4227/31250)⟩, ⟨479, true, (58277/250000)⟩, ⟨569, true, (1109/8000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨135, false, (144019/200000)⟩, ⟨248, true, (128819/1000000)⟩, ⟨269, false, (155251/250000)⟩, ⟨245, true, (40653/125000)⟩, ⟨24, true, (407017/1000000)⟩, ⟨147, true, (146027/1000000)⟩, ⟨149, true, (142433/1000000)⟩, ⟨234, true, (62277/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 26, 27, 30, 34, 37, 40, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [24, 2, 6, 20, 29], ⟨235, true, (165389/1000000)⟩⟩, ⟨.polynomial 60, [25, 44, 7, 6, 30], ⟨237, true, (34257/250000)⟩⟩, ⟨.polynomial 45, [49, 11, 8, 20, 30], ⟨234, true, (124819/1000000)⟩⟩, ⟨.polynomial 11, [11, 48, 54, 49, 35], ⟨146, true, (8919/62500)⟩⟩, ⟨.polynomial 50, [1, 0, 49, 46, 34], ⟨346, true, (46979/500000)⟩⟩, ⟨.polynomial 62, [25, 28, 51, 42, 34], ⟨145, true, (63243/500000)⟩⟩, ⟨.polynomial 51, [51, 20, 15, 42, 10], ⟨469, true, (162637/1000000)⟩⟩, ⟨.polynomial 13, [49, 41, 8, 1, 24], ⟨149, true, (71257/500000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (71257/500000)⟩, ⟨469, true, (162637/1000000)⟩, ⟨145, true, (63243/500000)⟩, ⟨346, true, (46979/500000)⟩, ⟨146, true, (8919/62500)⟩, ⟨234, true, (124819/1000000)⟩, ⟨237, true, (34257/250000)⟩, ⟨235, true, (165389/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 53, [13, 24, 51, 30, 11], ⟨127, true, (23381/200000)⟩⟩, ⟨.polynomial 46, [9, 1, 58, 18, 40], ⟨129, true, (103831/1000000)⟩⟩, ⟨.polynomial 15, [6, 53, 43, 19, 46, 0, 29], ⟨147, true, (146153/1000000)⟩⟩, ⟨.polynomial 16, [32, 51, 56, 63, 62, 10, 38], ⟨26, true, (692/3125)⟩⟩, ⟨.polynomial 18, [9, 27, 21, 52, 18, 50, 38], ⟨256, true, (69729/500000)⟩⟩, ⟨.polynomial 21, [1, 64, 58], ⟨24, true, (5093/12500)⟩⟩, ⟨.polynomial 23, [64, 26, 3], ⟨14, true, (72981/200000)⟩⟩, ⟨.polynomial 25, [13, 58, 54], ⟨239, true, (80757/250000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (80757/250000)⟩, ⟨14, true, (72981/200000)⟩, ⟨24, true, (5093/12500)⟩, ⟨256, true, (69729/500000)⟩, ⟨26, true, (692/3125)⟩, ⟨147, true, (146153/1000000)⟩, ⟨129, true, (103831/1000000)⟩, ⟨127, true, (23381/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 26, [61, 3, 54], ⟨245, true, (162729/500000)⟩⟩, ⟨.polynomial 55, [62, 46, 10], ⟨269, false, (310429/500000)⟩⟩, ⟨.polynomial 56, [9, 29, 51], ⟨126, true, (360199/1000000)⟩⟩, ⟨.polynomial 57, [14, 59, 57], ⟨345, true, (139979/500000)⟩⟩, ⟨.polynomial 29, [55, 24], ⟨248, true, (64447/500000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (360021/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 67, 73, 10, 7, 68], ⟨146, true, (142721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 0, 4, 68, 20, 65], ⟨346, true, (93961/1000000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (93961/1000000)⟩, ⟨146, true, (142721/1000000)⟩, ⟨135, false, (360021/500000)⟩, ⟨248, true, (64447/500000)⟩, ⟨345, true, (139979/500000)⟩, ⟨126, true, (360199/1000000)⟩, ⟨269, false, (310429/500000)⟩, ⟨245, true, (162729/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [28, 60, 35, 69, 26, 61, 37], ⟨569, true, (138711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [54, 39, 68, 30, 22, 9], ⟨237, true, (137183/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [51, 59, 37, 17, 35, 18, 19], ⟨479, true, (3644/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [52, 60, 38, 18, 29, 61, 2], ⟨579, true, (135333/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 38, 71, 39, 81, 35, 77], ⟨17, true, (125767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [56, 67, 69, 5, 3, 34, 73], ⟨267, true, (150487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [57, 68, 70, 6, 69, 3, 2], ⟨679, true, (16199/125000)⟩⟩, ⟨.polynomial 35, [67, 0], ⟨249, true, (364721/500000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (364721/500000)⟩, ⟨679, true, (16199/125000)⟩, ⟨267, true, (150487/1000000)⟩, ⟨17, true, (125767/1000000)⟩, ⟨579, true, (135333/1000000)⟩, ⟨479, true, (3644/15625)⟩, ⟨237, true, (137183/1000000)⟩, ⟨569, true, (138711/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨249, true, (364721/500000)⟩, ⟨679, true, (16199/125000)⟩, ⟨267, true, (150487/1000000)⟩, ⟨17, true, (125767/1000000)⟩, ⟨579, true, (135333/1000000)⟩, ⟨479, true, (3644/15625)⟩, ⟨237, true, (137183/1000000)⟩, ⟨569, true, (138711/1000000)⟩, ⟨135, false, (360021/500000)⟩, ⟨248, true, (64447/500000)⟩, ⟨269, false, (310429/500000)⟩, ⟨245, true, (162729/500000)⟩, ⟨24, true, (5093/12500)⟩, ⟨147, true, (146153/1000000)⟩, ⟨129, true, (103831/1000000)⟩, ⟨149, true, (71257/500000)⟩, ⟨234, true, (124819/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 18, 21, 22, 24, 29, 33, 48, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [44, 3, 13], ⟨14, true, (9123/25000)⟩⟩, ⟨.polynomial 38, [4, 43, 28], ⟨16, true, (311767/1000000)⟩⟩, ⟨.polynomial 39, [8, 39, 35], ⟨239, true, (323183/1000000)⟩⟩, ⟨.polynomial 40, [42, 5, 33], ⟨247, true, (336487/1000000)⟩⟩, ⟨.polynomial 3, [27, 41, 9], ⟨247, false, (550279/1000000)⟩⟩, ⟨.polynomial 3, [28, 1, 42], ⟨479, false, (13969/31250)⟩⟩, ⟨.polynomial 41, [44, 43, 10], ⟨259, true, (321333/1000000)⟩⟩, ⟨.polynomial 6, [19, 21, 54, 7, 31], ⟨29, true, (125663/1000000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (125663/1000000)⟩, ⟨259, true, (321333/1000000)⟩, ⟨479, false, (13969/31250)⟩, ⟨247, false, (550279/1000000)⟩, ⟨247, true, (336487/1000000)⟩, ⟨239, true, (323183/1000000)⟩, ⟨16, true, (311767/1000000)⟩, ⟨14, true, (9123/25000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 7, [24, 1, 5, 19, 31], ⟨235, true, (165763/1000000)⟩⟩, ⟨.polynomial 60, [25, 46, 6, 5, 32], ⟨237, true, (68657/500000)⟩⟩, ⟨.polynomial 45, [51, 10, 7, 19, 32], ⟨234, true, (124923/1000000)⟩⟩, ⟨.polynomial 11, [10, 50, 56, 51, 37], ⟨146, true, (35681/250000)⟩⟩, ⟨.polynomial 50, [1, 0, 51, 48, 36], ⟨346, true, (46989/500000)⟩⟩, ⟨.polynomial 62, [24, 28, 53, 44, 36], ⟨145, true, (63277/500000)⟩⟩, ⟨.polynomial 51, [53, 19, 14, 44, 9], ⟨469, true, (81347/500000)⟩⟩, ⟨.polynomial 13, [51, 43, 32, 1, 23], ⟨149, true, (142553/1000000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (142553/1000000)⟩, ⟨469, true, (81347/500000)⟩, ⟨145, true, (63277/500000)⟩, ⟨346, true, (46989/500000)⟩, ⟨146, true, (35681/250000)⟩, ⟨234, true, (124923/1000000)⟩, ⟨237, true, (68657/500000)⟩, ⟨235, true, (165763/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 53, [12, 34, 53, 29, 10], ⟨127, true, (117031/1000000)⟩⟩, ⟨.polynomial 46, [9, 1, 60, 17, 42], ⟨129, true, (20771/200000)⟩⟩, ⟨.polynomial 15, [6, 55, 45, 18, 48, 0, 28], ⟨147, true, (731/5000)⟩⟩, ⟨.polynomial 16, [31, 53, 58, 65, 64, 10, 40], ⟨26, true, (277/1250)⟩⟩, ⟨.polynomial 18, [9, 27, 20, 54, 17, 52, 40], ⟨256, true, (34887/250000)⟩⟩, ⟨.polynomial 21, [1, 66, 60], ⟨24, true, (1019/2500)⟩⟩, ⟨.polynomial 23, [66, 25, 3], ⟨14, true, (364967/1000000)⟩⟩, ⟨.polynomial 25, [13, 60, 56], ⟨239, true, (161657/500000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (161657/500000)⟩, ⟨14, true, (364967/1000000)⟩, ⟨24, true, (1019/2500)⟩, ⟨256, true, (34887/250000)⟩, ⟨26, true, (277/1250)⟩, ⟨147, true, (731/5000)⟩, ⟨129, true, (20771/200000)⟩, ⟨127, true, (117031/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 26, [63, 3, 56], ⟨245, true, (81387/250000)⟩⟩, ⟨.polynomial 55, [64, 48, 10], ⟨269, false, (620801/1000000)⟩⟩, ⟨.polynomial 56, [9, 28, 53], ⟨126, true, (180259/500000)⟩⟩, ⟨.polynomial 57, [14, 61, 59], ⟨345, true, (139989/500000)⟩⟩, ⟨.polynomial 29, [57, 23], ⟨248, true, (128923/1000000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (360011/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 69, 75, 10, 7, 70], ⟨146, true, (14273/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 0, 4, 70, 20, 67], ⟨346, true, (93979/1000000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (93979/1000000)⟩, ⟨146, true, (14273/100000)⟩, ⟨135, false, (360011/500000)⟩, ⟨248, true, (128923/1000000)⟩, ⟨345, true, (139989/500000)⟩, ⟨126, true, (180259/500000)⟩, ⟨269, false, (620801/1000000)⟩, ⟨245, true, (81387/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 62, 34, 71, 25, 63, 36], ⟨569, true, (138743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 38, 70, 29, 22, 9], ⟨237, true, (1099/8000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [53, 61, 36, 17, 34, 18, 19], ⟨479, true, (233263/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [54, 62, 37, 18, 28, 63, 2], ⟨579, true, (135359/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 37, 73, 38, 83, 34, 79], ⟨17, true, (31443/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 69, 71, 5, 3, 33, 75], ⟨267, true, (37641/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [59, 70, 72, 6, 71, 3, 2], ⟨679, true, (16201/125000)⟩⟩, ⟨.polynomial 35, [69, 0], ⟨249, true, (364729/500000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (364729/500000)⟩, ⟨679, true, (16201/125000)⟩, ⟨267, true, (37641/250000)⟩, ⟨17, true, (31443/250000)⟩, ⟨579, true, (135359/1000000)⟩, ⟨479, true, (233263/1000000)⟩, ⟨237, true, (1099/8000)⟩, ⟨569, true, (138743/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨249, true, (364729/500000)⟩, ⟨679, true, (16201/125000)⟩, ⟨267, true, (37641/250000)⟩, ⟨17, true, (31443/250000)⟩, ⟨579, true, (135359/1000000)⟩, ⟨479, true, (233263/1000000)⟩, ⟨237, true, (1099/8000)⟩, ⟨569, true, (138743/1000000)⟩, ⟨135, false, (360011/500000)⟩, ⟨248, true, (128923/1000000)⟩, ⟨269, false, (620801/1000000)⟩, ⟨245, true, (81387/250000)⟩, ⟨24, true, (1019/2500)⟩, ⟨147, true, (731/5000)⟩, ⟨129, true, (20771/200000)⟩, ⟨149, true, (142553/1000000)⟩, ⟨234, true, (124923/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 18, 21, 22, 24, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [44, 3, 13], ⟨14, true, (91243/250000)⟩⟩, ⟨.polynomial 38, [4, 43, 28], ⟨16, true, (77943/250000)⟩⟩, ⟨.polynomial 39, [8, 39, 35], ⟨239, true, (2587/8000)⟩⟩, ⟨.polynomial 40, [42, 5, 33], ⟨247, true, (84141/250000)⟩⟩, ⟨.polynomial 3, [27, 41, 9], ⟨247, false, (68779/125000)⟩⟩, ⟨.polynomial 3, [28, 1, 42], ⟨479, false, (446931/1000000)⟩⟩, ⟨.polynomial 41, [44, 43, 10], ⟨259, true, (321359/1000000)⟩⟩, ⟨.polynomial 6, [19, 21, 54, 7, 31], ⟨29, true, (62847/500000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (62847/500000)⟩, ⟨259, true, (321359/1000000)⟩, ⟨479, false, (446931/1000000)⟩, ⟨247, false, (68779/125000)⟩, ⟨247, true, (84141/250000)⟩, ⟨239, true, (2587/8000)⟩, ⟨16, true, (77943/250000)⟩, ⟨14, true, (91243/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 7, [24, 1, 5, 19, 31], ⟨235, true, (16591/100000)⟩⟩, ⟨.polynomial 60, [25, 46, 6, 5, 32], ⟨237, true, (137427/1000000)⟩⟩, ⟨.polynomial 45, [51, 10, 7, 19, 32], ⟨234, true, (124963/1000000)⟩⟩, ⟨.polynomial 11, [10, 50, 56, 51, 37], ⟨146, true, (142731/1000000)⟩⟩, ⟨.polynomial 50, [1, 0, 51, 48, 36], ⟨346, true, (18797/200000)⟩⟩, ⟨.polynomial 62, [24, 28, 53, 44, 36], ⟨145, true, (126583/1000000)⟩⟩, ⟨.polynomial 51, [53, 19, 14, 44, 9], ⟨469, true, (81359/500000)⟩⟩, ⟨.polynomial 13, [51, 43, 32, 1, 23], ⟨149, true, (142569/1000000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (142569/1000000)⟩, ⟨469, true, (81359/500000)⟩, ⟨145, true, (126583/1000000)⟩, ⟨346, true, (18797/200000)⟩, ⟨146, true, (142731/1000000)⟩, ⟨234, true, (124963/1000000)⟩, ⟨237, true, (137427/1000000)⟩, ⟨235, true, (16591/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [12, 34, 53, 29, 10], ⟨127, true, (117081/1000000)⟩⟩, ⟨.polynomial 46, [9, 1, 60, 17, 42], ⟨129, true, (20773/200000)⟩⟩, ⟨.polynomial 15, [6, 55, 45, 18, 48, 0, 28], ⟨147, true, (146219/1000000)⟩⟩, ⟨.polynomial 16, [31, 53, 58, 65, 64, 10, 40], ⟨26, true, (221661/1000000)⟩⟩, ⟨.polynomial 18, [9, 27, 20, 54, 17, 52, 40], ⟨256, true, (139583/1000000)⟩⟩, ⟨.polynomial 21, [1, 66, 60], ⟨24, true, (407661/1000000)⟩⟩, ⟨.polynomial 23, [66, 25, 3], ⟨14, true, (364991/1000000)⟩⟩, ⟨.polynomial 25, [13, 60, 56], ⟨239, true, (323427/1000000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (323427/1000000)⟩, ⟨14, true, (364991/1000000)⟩, ⟨24, true, (407661/1000000)⟩, ⟨256, true, (139583/1000000)⟩, ⟨26, true, (221661/1000000)⟩, ⟨147, true, (146219/1000000)⟩, ⟨129, true, (20773/200000)⟩, ⟨127, true, (117081/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 26, [63, 3, 56], ⟨245, true, (325583/1000000)⟩⟩, ⟨.polynomial 55, [64, 48, 10], ⟨269, false, (620777/1000000)⟩⟩, ⟨.polynomial 56, [9, 28, 53], ⟨126, true, (72129/200000)⟩⟩, ⟨.polynomial 57, [14, 61, 59], ⟨345, true, (55997/200000)⟩⟩, ⟨.polynomial 29, [57, 23], ⟨248, true, (16117/125000)⟩⟩, ⟨.polynomial 34, [1], ⟨135, false, (144003/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 69, 75, 10, 7, 70], ⟨146, true, (142733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 0, 4, 70, 20, 67], ⟨346, true, (46993/500000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (46993/500000)⟩, ⟨146, true, (142733/1000000)⟩, ⟨135, false, (144003/200000)⟩, ⟨248, true, (16117/125000)⟩, ⟨345, true, (55997/200000)⟩, ⟨126, true, (72129/200000)⟩, ⟨269, false, (620777/1000000)⟩, ⟨245, true, (325583/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 62, 34, 71, 25, 63, 36], ⟨569, true, (34689/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 38, 70, 29, 22, 9], ⟨237, true, (137451/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [53, 61, 36, 17, 34, 18, 19], ⟨479, true, (116641/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [54, 62, 37, 18, 28, 63, 2], ⟨579, true, (135369/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 37, 73, 38, 83, 34, 79], ⟨17, true, (62887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 69, 71, 5, 3, 33, 75], ⟨267, true, (30119/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [59, 70, 72, 6, 71, 3, 2], ⟨679, true, (25923/200000)⟩⟩, ⟨.polynomial 35, [69, 0], ⟨249, true, (145893/200000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (145893/200000)⟩, ⟨679, true, (25923/200000)⟩, ⟨267, true, (30119/200000)⟩, ⟨17, true, (62887/500000)⟩, ⟨579, true, (135369/1000000)⟩, ⟨479, true, (116641/500000)⟩, ⟨237, true, (137451/1000000)⟩, ⟨569, true, (34689/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨249, true, (145893/200000)⟩, ⟨679, true, (25923/200000)⟩, ⟨267, true, (30119/200000)⟩, ⟨17, true, (62887/500000)⟩, ⟨579, true, (135369/1000000)⟩, ⟨479, true, (116641/500000)⟩, ⟨237, true, (137451/1000000)⟩, ⟨569, true, (34689/250000)⟩, ⟨146, true, (142733/1000000)⟩, ⟨135, false, (144003/200000)⟩, ⟨248, true, (16117/125000)⟩, ⟨269, false, (620777/1000000)⟩, ⟨245, true, (325583/1000000)⟩, ⟨24, true, (407661/1000000)⟩, ⟨147, true, (146219/1000000)⟩, ⟨129, true, (20773/200000)⟩, ⟨149, true, (142569/1000000)⟩, ⟨234, true, (124963/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨345, false, (23253/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 18, 21, 22, 24, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 38, [3, 42, 28], ⟨16, true, (155887/500000)⟩⟩, ⟨.polynomial 39, [7, 38, 34], ⟨239, true, (323451/1000000)⟩⟩, ⟨.polynomial 40, [41, 4, 32], ⟨247, true, (67319/200000)⟩⟩, ⟨.polynomial 3, [27, 40, 8], ⟨247, false, (550213/1000000)⟩⟩, ⟨.polynomial 3, [28, 1, 41], ⟨479, false, (4469/10000)⟩⟩, ⟨.polynomial 41, [43, 42, 9], ⟨259, true, (321369/1000000)⟩⟩, ⟨.polynomial 6, [19, 21, 53, 6, 31], ⟨29, true, (125707/1000000)⟩⟩, ⟨.polynomial 7, [24, 1, 5, 19, 31], ⟨235, true, (165967/1000000)⟩⟩]
def state49 : List Endpoint := [⟨235, true, (165967/1000000)⟩, ⟨29, true, (125707/1000000)⟩, ⟨259, true, (321369/1000000)⟩, ⟨479, false, (4469/10000)⟩, ⟨247, false, (550213/1000000)⟩, ⟨247, true, (67319/200000)⟩, ⟨239, true, (323451/1000000)⟩, ⟨16, true, (155887/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [25, 45, 6, 5, 32], ⟨237, true, (2148/15625)⟩⟩, ⟨.polynomial 45, [50, 9, 7, 19, 32], ⟨234, true, (6249/50000)⟩⟩, ⟨.polynomial 50, [0, 18, 49, 46, 35], ⟨346, true, (23497/250000)⟩⟩, ⟨.polynomial 62, [23, 27, 51, 42, 35], ⟨145, true, (25319/200000)⟩⟩, ⟨.polynomial 51, [51, 17, 12, 42, 8], ⟨469, true, (20341/125000)⟩⟩, ⟨.polynomial 13, [49, 42, 31, 1, 22], ⟨149, true, (5703/40000)⟩⟩, ⟨.polynomial 53, [11, 33, 51, 28, 9], ⟨127, true, (117101/1000000)⟩⟩, ⟨.polynomial 46, [8, 1, 58, 15, 41], ⟨129, true, (103869/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (103869/1000000)⟩, ⟨127, true, (117101/1000000)⟩, ⟨149, true, (5703/40000)⟩, ⟨469, true, (20341/125000)⟩, ⟨145, true, (25319/200000)⟩, ⟨346, true, (23497/250000)⟩, ⟨234, true, (6249/50000)⟩, ⟨237, true, (2148/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 15, [24, 53, 44, 16, 46, 0, 27], ⟨147, true, (73113/500000)⟩⟩, ⟨.polynomial 16, [30, 51, 56, 63, 62, 9, 39], ⟨26, true, (55421/250000)⟩⟩, ⟨.polynomial 18, [8, 25, 18, 52, 16, 50, 39], ⟨256, true, (139597/1000000)⟩⟩, ⟨.polynomial 21, [1, 64, 58], ⟨24, true, (101921/250000)⟩⟩, ⟨.polynomial 23, [64, 23, 3], ⟨14, true, (73/200)⟩⟩, ⟨.polynomial 25, [12, 58, 54], ⟨239, true, (20217/62500)⟩⟩, ⟨.polynomial 26, [61, 3, 54], ⟨245, true, (325597/1000000)⟩⟩, ⟨.polynomial 55, [62, 47, 10], ⟨269, false, (620767/1000000)⟩⟩]
def state51 : List Endpoint := [⟨269, false, (620767/1000000)⟩, ⟨245, true, (325597/1000000)⟩, ⟨239, true, (20217/62500)⟩, ⟨14, true, (73/200)⟩, ⟨24, true, (101921/250000)⟩, ⟨256, true, (139597/1000000)⟩, ⟨26, true, (55421/250000)⟩, ⟨147, true, (73113/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [9, 26, 52], ⟨126, true, (45087/125000)⟩⟩, ⟨.polynomial 57, [14, 59, 57], ⟨345, true, (69997/250000)⟩⟩, ⟨.polynomial 34, [0], ⟨135, false, (180003/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 66, 72, 9, 6, 67], ⟨146, true, (71367/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 0, 3, 67, 18, 64], ⟨346, true, (93989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [25, 59, 31, 68, 23, 60, 33], ⟨569, true, (138761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [54, 35, 67, 27, 20, 8], ⟨237, true, (68741/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [51, 59, 33, 16, 31, 17, 18], ⟨479, true, (23329/100000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (23329/100000)⟩, ⟨237, true, (68741/500000)⟩, ⟨569, true, (138761/1000000)⟩, ⟨346, true, (93989/1000000)⟩, ⟨146, true, (71367/500000)⟩, ⟨135, false, (180003/250000)⟩, ⟨345, true, (69997/250000)⟩, ⟨126, true, (45087/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨479, true, (23329/100000)⟩, ⟨237, true, (68741/500000)⟩, ⟨569, true, (138761/1000000)⟩, ⟨346, true, (93989/1000000)⟩, ⟨146, true, (71367/500000)⟩, ⟨135, false, (180003/250000)⟩, ⟨269, false, (620767/1000000)⟩, ⟨245, true, (325597/1000000)⟩, ⟨24, true, (101921/250000)⟩, ⟨129, true, (103869/1000000)⟩, ⟨127, true, (117101/1000000)⟩, ⟨149, true, (5703/40000)⟩, ⟨234, true, (6249/50000)⟩, ⟨259, true, (321369/1000000)⟩, ⟨247, true, (67319/200000)⟩, ⟨16, true, (155887/500000)⟩, ⟨679, true, (25923/200000)⟩, ⟨267, true, (30119/200000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (23253/50000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600931593/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 8, 9, 12, 16, 17, 18, 22, 26, 29, 31, 33, 34, 50, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [19, 25, 17, 10, 13, 26, 2], ⟨579, true, (33843/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [7, 17, 35, 18, 43, 16, 39], ⟨17, true, (5031/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [22, 31, 33, 5, 3, 16, 37], ⟨267, true, (150607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [23, 32, 34, 6, 33, 3, 2], ⟨679, true, (129617/1000000)⟩⟩, ⟨.polynomial 35, [31, 0], ⟨249, true, (729467/1000000)⟩⟩, ⟨.polynomial 39, [6, 39, 35], ⟨239, true, (161741/500000)⟩⟩, ⟨.polynomial 40, [42, 3, 33], ⟨247, true, (336607/1000000)⟩⟩, ⟨.polynomial 41, [42, 41, 6], ⟨259, true, (80343/250000)⟩⟩]
def state53 : List Endpoint := [⟨259, true, (80343/250000)⟩, ⟨247, true, (336607/1000000)⟩, ⟨239, true, (161741/500000)⟩, ⟨249, true, (729467/1000000)⟩, ⟨679, true, (129617/1000000)⟩, ⟨267, true, (150607/1000000)⟩, ⟨17, true, (5031/40000)⟩, ⟨579, true, (33843/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [16, 17, 50, 3, 30], ⟨29, true, (7857/62500)⟩⟩, ⟨.polynomial 7, [21, 1, 3, 16, 30], ⟨235, true, (16599/100000)⟩⟩, ⟨.polynomial 60, [22, 44, 4, 3, 31], ⟨237, true, (13749/100000)⟩⟩, ⟨.polynomial 62, [18, 22, 48, 39, 32], ⟨145, true, (126599/1000000)⟩⟩, ⟨.polynomial 13, [45, 38, 30, 0, 17], ⟨149, true, (71289/500000)⟩⟩, ⟨.polynomial 46, [4, 0, 51, 8, 36], ⟨129, true, (103871/1000000)⟩⟩, ⟨.polynomial 15, [18, 48, 39, 9, 41, 0, 20], ⟨147, true, (146229/1000000)⟩⟩, ⟨.polynomial 16, [23, 46, 51, 56, 55, 5, 35], ⟨26, true, (110847/500000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (110847/500000)⟩, ⟨147, true, (146229/1000000)⟩, ⟨129, true, (103871/1000000)⟩, ⟨149, true, (71289/500000)⟩, ⟨145, true, (126599/1000000)⟩, ⟨237, true, (13749/100000)⟩, ⟨235, true, (16599/100000)⟩, ⟨29, true, (7857/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨26, true, (110847/500000)⟩, ⟨147, true, (146229/1000000)⟩, ⟨237, true, (13749/100000)⟩, ⟨249, true, (729467/1000000)⟩, ⟨17, true, (5031/40000)⟩, ⟨24, false, (69/100)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 5, 11, 14, 40, 46, 47, 48, 49, 50, 52, 53, 55, 56] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 23, [13, 4, 1], ⟨14, true, (91251/250000)⟩⟩, ⟨.polynomial 25, [3, 11, 7], ⟨239, true, (32349/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [7, 13, 16, 2, 1, 14], ⟨146, true, (28547/200000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (28547/200000)⟩, ⟨239, true, (32349/100000)⟩, ⟨14, true, (91251/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-91251/250000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-32349/100000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-729467/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-28547/200000),[])]
def factor6 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-146229/1000000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (91251/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((91251/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (32349/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((32349/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (729467/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((729467/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (28547/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((28547/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (146229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((146229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(511491/1000000)), ((31/251),(110601/200000)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((628603/1000000),(220/251)), ((149179/500000),(2293/3125)), ((43301/200000),(629483/1000000)), ((152881/500000),(365133/500000)), ((141429/200000),1), ((31/251),(260199/500000)), ((31/251),(199007/500000)), ((197437/250000),1)]

def box0 : Box := [((31/251),(511491/1000000)), ((31/251),(110601/200000)), ((26747/50000),(220/251)), ((107069/200000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313653/500000),(220/251)), ((283069/1000000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305583/1000000),(365133/500000)), ((28263/40000),1), ((31/251),(260199/500000)), ((31/251),(199177/500000)), ((197437/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(511491/1000000)⟩, ⟨1,1,false,(110601/200000)⟩, ⟨2,12,false,(199177/500000)⟩, ⟨2,13,true,(197437/250000)⟩, ⟨3,10,true,(28263/40000)⟩, ⟨4,3,true,(107069/200000)⟩, ⟨5,7,false,(2293/3125)⟩, ⟨6,9,false,(365133/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(511491/1000000)), ((31/251),(110601/200000)), ((107069/200000),(220/251)), ((107069/200000),(220/251)), ((107069/200000),(220/251)), ((107069/200000),(220/251)), ((31397/50000),(220/251)), ((148521/500000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305671/1000000),(365133/500000)), ((706923/1000000),1), ((31/251),(260199/500000)), ((31/251),(199073/500000)), ((197437/250000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(305671/1000000)⟩, ⟨8,7,true,(148521/500000)⟩, ⟨9,6,true,(31397/50000)⟩, ⟨10,5,true,(107069/200000)⟩, ⟨11,4,true,(107069/200000)⟩, ⟨12,2,true,(107069/200000)⟩, ⟨2,12,false,(199073/500000)⟩, ⟨3,10,true,(706923/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(511491/1000000)), ((31/251),(110601/200000)), ((535603/1000000),(220/251)), ((535603/1000000),(220/251)), ((535603/1000000),(220/251)), ((535603/1000000),(220/251)), ((125669/200000),(220/251)), ((59569/200000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305727/1000000),(365133/500000)), ((706923/1000000),1), ((31/251),(260199/500000)), ((31/251),(199007/500000)), ((197437/250000),1)]
def cutGroup2 : List Cut := [⟨4,3,true,(535603/1000000)⟩, ⟨7,9,true,(305727/1000000)⟩, ⟨8,7,true,(59569/200000)⟩, ⟨9,6,true,(125669/200000)⟩, ⟨10,5,true,(535603/1000000)⟩, ⟨11,4,true,(535603/1000000)⟩, ⟨12,2,true,(535603/1000000)⟩, ⟨2,12,false,(199007/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,10,true,(141429/200000)⟩, ⟨4,3,true,(535767/1000000)⟩, ⟨7,9,true,(152881/500000)⟩, ⟨8,7,true,(149179/500000)⟩, ⟨9,6,true,(628603/1000000)⟩, ⟨10,5,true,(535767/1000000)⟩, ⟨11,4,true,(535767/1000000)⟩, ⟨12,2,true,(535767/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-33813459045323/251000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3492909980459/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-17289402241/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3210880929/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-52973087041/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2662319226343/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((19169606177573/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,7,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2253668790887/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164560161149461/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨478, false, (29616111/50200000)⟩, ⟨139, false, (77827597225619/125500000000000)⟩, ⟨138, false, (86056545445883/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (15596273791817/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨39, false, (25748473467/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52379911471/63001000000)⟩, ⟨29, false, (66999767/125500000)⟩, ⟨12, false, (20903589/50200000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (137753/1000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨34, true, (86439838850539/251000000000000)⟩, ⟨26, true, (6251683541/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (77827597225619/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((77827597225619/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (86056545445883/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((86056545445883/125500000000000))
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
    cap_seed hs (3,4,9) true (52012196973/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52012196973/63001000000))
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
    cap_seed hs (3,4,5) true (464233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464233/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10540586381/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10540586381/12600200000))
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
    cap_seed hs (2,4,7) true (15596273791817/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((15596273791817/25100000000000))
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
    cap_seed hs (2,4,5) true (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164560161149461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (52012196973/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52012196973/63001000000))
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
    cap_seed hs (0,4,5) true (164560161149461/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164560161149461/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (25748473467/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25748473467/31500500000))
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
    cap_seed hs (0,3,4) true (52379911471/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52379911471/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (66999767/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((66999767/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (20903589/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((20903589/50200000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (137753/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-137753/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535767/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535767/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535767/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535767/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (86439838850539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-86439838850539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (6251683541/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-6251683541/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,7,9⟩
def clause : Clause := [[(-1,[135, 379]), (1,[357, 139]), (-1,[359, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 71, 57], ⟨24, true, (285231/1000000)⟩⟩, ⟨.polynomial 1, [12, 58, 36], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [11, 59, 33], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [12, 59, 54], ⟨479, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [79, 73, 78, 74, 20], ⟨37, true, (124849/1000000)⟩⟩, ⟨.polynomial 5, [83, 63, 82, 67, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [5, 58, 83, 61, 17], ⟨29, true, (1039/10000)⟩⟩, ⟨.polynomial 7, [69, 60, 67, 66, 16], ⟨235, true, (29603/250000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (29603/250000)⟩, ⟨29, true, (1039/10000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (124849/1000000)⟩, ⟨479, false, (100899/200000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (285231/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 59, 64, 60, 17], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [84, 53, 83, 57, 15], ⟨36, true, (551/3125)⟩⟩, ⟨.polynomial 10, [4, 56, 71, 59, 12], ⟨234, true, (10851/100000)⟩⟩, ⟨.polynomial 11, [56, 50, 54, 52, 12], ⟨357, true, (20201/200000)⟩⟩, ⟨.polynomial 12, [84, 69, 83, 70, 35], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [90, 47, 79, 71, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 14, [63, 42, 54, 52, 17], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 15, [71, 54, 66, 62, 11], ⟨237, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨146, true, (131143/1000000)⟩, ⟨357, true, (20201/200000)⟩, ⟨234, true, (10851/100000)⟩, ⟨36, true, (551/3125)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 67, 42, 71, 49, 2, 13], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 17, [16, 61, 74, 91, 88, 9, 23], ⟨26, true, (5881/31250)⟩⟩, ⟨.polynomial 18, [75, 6, 51, 10, 74, 62, 24], ⟨267, true, (12481/125000)⟩⟩, ⟨.polynomial 19, [8, 46, 74, 63, 79, 56, 23], ⟨256, true, (12183/100000)⟩⟩, ⟨.polynomial 20, [76, 45, 71, 7, 75, 46, 18], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 21, [6, 2, 7, 54, 76, 47, 32], ⟨679, true, (6051/62500)⟩⟩, ⟨.polynomial 22, [4, 93, 79], ⟨24, true, (23387/62500)⟩⟩, ⟨.polynomial 23, [13, 94, 71], ⟨34, true, (4529/12500)⟩⟩]
def state2 : List Endpoint := [⟨34, true, (4529/12500)⟩, ⟨24, true, (23387/62500)⟩, ⟨679, true, (6051/62500)⟩, ⟨479, true, (18589/125000)⟩, ⟨256, true, (12183/100000)⟩, ⟨267, true, (12481/125000)⟩, ⟨26, true, (5881/31250)⟩, ⟨147, true, (62113/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 91, 7], ⟨14, true, (155113/500000)⟩⟩, ⟨.polynomial 25, [95, 88, 4], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 26, [10, 77, 65], ⟨239, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [84, 7, 64], ⟨245, true, (30783/100000)⟩⟩, ⟨.polynomial 28, [85, 9, 61], ⟨247, true, (35731/125000)⟩⟩, ⟨.polynomial 29, [2, 30], ⟨123, true, (56877/500000)⟩⟩, ⟨.polynomial 30, [5, 46], ⟨15, true, (6963/62500)⟩⟩, ⟨.polynomial 31, [61, 41], ⟨248, true, (3423/31250)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (3423/31250)⟩, ⟨15, true, (6963/62500)⟩, ⟨123, true, (56877/500000)⟩, ⟨247, true, (35731/125000)⟩, ⟨245, true, (30783/100000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨14, true, (155113/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 38], ⟨357, true, (152391/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨13, true, (6963/62500)⟩⟩, ⟨.polynomial 34, [83], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 35, [85], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [59, 93, 107, 18, 57, 51], ⟨16, false, (606133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [60, 94, 108, 19, 57, 50], ⟨69, false, (337493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [61, 95, 109, 20, 115, 49], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [62, 96, 110, 21, 32, 48], ⟨269, false, (313109/500000)⟩⟩]
def state4 : List Endpoint := [⟨269, false, (313109/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨69, false, (337493/500000)⟩, ⟨16, false, (606133/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (6963/62500)⟩, ⟨357, true, (152391/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨269, false, (313109/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨69, false, (337493/500000)⟩, ⟨16, false, (606133/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (6963/62500)⟩, ⟨357, true, (152391/1000000)⟩, ⟨248, true, (3423/31250)⟩, ⟨15, true, (6963/62500)⟩, ⟨123, true, (56877/500000)⟩, ⟨247, true, (35731/125000)⟩, ⟨245, true, (30783/100000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨14, true, (155113/500000)⟩, ⟨34, true, (4529/12500)⟩, ⟨24, true, (23387/62500)⟩, ⟨679, true, (6051/62500)⟩, ⟨256, true, (12183/100000)⟩, ⟨267, true, (12481/125000)⟩, ⟨26, true, (5881/31250)⟩, ⟨147, true, (62113/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (10851/100000)⟩, ⟨36, true, (551/3125)⟩, ⟨127, true, (103239/1000000)⟩, ⟨37, true, (124849/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨139, false, (77827597225619/125500000000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨39, false, (25748473467/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52379911471/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 29, 30, 31, 35, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 66, 68, 69, 70, 72, 73, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 117, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [46, 71, 82, 21, 6, 10, 32], ⟨136, false, (304937/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [47, 72, 83, 22, 16, 73], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [48, 73, 84, 23, 16, 72], ⟨469, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [47, 67, 85, 29, 12, 65, 59], ⟨156, true, (161441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [47, 11, 84, 32, 81, 62, 53], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [47, 62, 79, 33, 88, 71, 59], ⟨457, true, (33831/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [47, 0, 86, 87, 52, 44], ⟨247, false, (293623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [47, 59, 82, 89, 93, 32, 80], ⟨236, true, (18983/200000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (18983/200000)⟩, ⟨247, false, (293623/500000)⟩, ⟨457, true, (33831/250000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (161441/1000000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (304937/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [11, 56, 84, 86, 22, 31, 5], ⟨479, true, (75459/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [11, 27, 83, 85, 95, 1, 22], ⟨237, true, (120249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [48, 65, 29, 81, 55, 51], ⟨56, false, (292867/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 33, 38, 22, 79, 65, 60], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [5, 65, 32, 83, 80, 66, 0], ⟨569, true, (12663/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 4, 80, 24, 85, 37], ⟨127, true, (13167/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 64, 0, 83, 6, 75, 74], ⟨367, true, (11389/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [16, 63, 35, 1, 85, 38, 12], ⟨479, true, (203353/1000000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (203353/1000000)⟩, ⟨367, true, (11389/100000)⟩, ⟨127, true, (13167/125000)⟩, ⟨569, true, (12663/100000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨56, false, (292867/500000)⟩, ⟨237, true, (120249/1000000)⟩, ⟨479, true, (75459/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨479, true, (203353/1000000)⟩, ⟨367, true, (11389/100000)⟩, ⟨127, true, (13167/125000)⟩, ⟨569, true, (12663/100000)⟩, ⟨56, false, (292867/500000)⟩, ⟨237, true, (120249/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (161441/1000000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (304937/500000)⟩, ⟨269, false, (313109/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (3423/31250)⟩, ⟨247, true, (35731/125000)⟩, ⟨245, true, (30783/100000)⟩, ⟨34, true, (4529/12500)⟩, ⟨24, true, (23387/62500)⟩, ⟨679, true, (6051/62500)⟩, ⟨267, true, (12481/125000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (10851/100000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨139, false, (77827597225619/125500000000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 5, 6, 11, 12, 14, 15, 16, 17, 20, 21, 24, 27, 28, 32, 33, 34, 36, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 92, 93, 95, 96, 97, 98, 100, 101, 102] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [11, 39, 20, 2, 56, 40, 3], ⟨579, true, (126201/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 20, 56, 21, 69, 64, 63], ⟨17, true, (60311/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [29, 47, 51, 54, 19, 69], ⟨36, true, (89957/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [30, 48, 52, 55, 8, 18, 60], ⟨267, true, (34273/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [31, 49, 53, 56, 51, 4, 3], ⟨679, true, (60879/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [14, 44, 6, 53, 58, 13], ⟨147, true, (31617/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 45, 7, 54, 56, 13], ⟨157, true, (106317/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [30, 45, 49, 50, 29, 12, 67], ⟨236, true, (4987/50000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (4987/50000)⟩, ⟨157, true, (106317/1000000)⟩, ⟨147, true, (31617/250000)⟩, ⟨679, true, (60879/500000)⟩, ⟨267, true, (34273/250000)⟩, ⟨36, true, (89957/500000)⟩, ⟨17, true, (60311/500000)⟩, ⟨579, true, (126201/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [51, 3], ⟨249, true, (90201/125000)⟩⟩, ⟨.polynomial 37, [6, 75, 61], ⟨34, true, (182957/500000)⟩⟩, ⟨.polynomial 38, [75, 8, 4], ⟨14, true, (34009/100000)⟩⟩, ⟨.polynomial 39, [9, 72, 50], ⟨16, true, (153311/500000)⟩⟩, ⟨.polynomial 40, [17, 67, 59], ⟨239, true, (306249/1000000)⟩⟩, ⟨.polynomial 41, [71, 9, 56], ⟨247, true, (80773/250000)⟩⟩, ⟨.polynomial 3, [44, 69, 14], ⟨247, false, (290071/500000)⟩⟩, ⟨.polynomial 3, [45, 1, 70], ⟨479, false, (460403/1000000)⟩⟩]
def state8 : List Endpoint := [⟨479, false, (460403/1000000)⟩, ⟨247, false, (290071/500000)⟩, ⟨247, true, (80773/250000)⟩, ⟨239, true, (306249/1000000)⟩, ⟨16, true, (153311/500000)⟩, ⟨14, true, (34009/100000)⟩, ⟨34, true, (182957/500000)⟩, ⟨249, true, (90201/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [73, 71, 15], ⟨259, true, (312201/1000000)⟩⟩, ⟨.polynomial 43, [69, 18, 60], ⟨347, true, (29989/100000)⟩⟩, ⟨.polynomial 44, [66, 19, 57], ⟨136, true, (29989/100000)⟩⟩, ⟨.polynomial 45, [67, 66, 25], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 4, [10, 84, 87, 85, 54], ⟨37, true, (3997/31250)⟩⟩, ⟨.polynomial 6, [39, 42, 89, 12, 52], ⟨29, true, (59031/500000)⟩⟩, ⟨.polynomial 7, [44, 5, 9, 38, 52], ⟨235, true, (73103/500000)⟩⟩, ⟨.polynomial 46, [83, 14, 10, 37, 51], ⟨234, true, (57419/500000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (57419/500000)⟩, ⟨235, true, (73103/500000)⟩, ⟨29, true, (59031/500000)⟩, ⟨37, true, (3997/31250)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (29989/100000)⟩, ⟨347, true, (29989/100000)⟩, ⟨259, true, (312201/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [83, 79, 10, 45, 54], ⟨127, true, (54733/500000)⟩⟩, ⟨.polynomial 12, [14, 83, 91, 84, 62], ⟨146, true, (139377/1000000)⟩⟩, ⟨.polynomial 14, [79, 66, 6, 72, 38], ⟨149, true, (14069/100000)⟩⟩, ⟨.polynomial 15, [13, 74, 82, 9, 11], ⟨237, true, (1573/12500)⟩⟩, ⟨.polynomial 47, [6, 1, 90, 19, 61], ⟨129, true, (101407/1000000)⟩⟩, ⟨.polynomial 48, [69, 94, 2, 93, 73, 27, 42], ⟨79, true, (107683/1000000)⟩⟩, ⟨.polynomial 16, [4, 85, 69, 21, 73, 1, 40], ⟨147, true, (5717/40000)⟩⟩, ⟨.polynomial 17, [49, 80, 89, 98, 97, 8, 58], ⟨26, true, (211581/1000000)⟩⟩]
def state10 : List Endpoint := [⟨26, true, (211581/1000000)⟩, ⟨147, true, (5717/40000)⟩, ⟨79, true, (107683/1000000)⟩, ⟨129, true, (101407/1000000)⟩, ⟨237, true, (1573/12500)⟩, ⟨149, true, (14069/100000)⟩, ⟨146, true, (139377/1000000)⟩, ⟨127, true, (54733/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [8, 35, 23, 81, 19, 77, 57], ⟨256, true, (667/5000)⟩⟩, ⟨.polynomial 22, [1, 99, 91], ⟨24, true, (397581/1000000)⟩⟩, ⟨.polynomial 25, [99, 4, 34], ⟨49, true, (101009/250000)⟩⟩, ⟨.polynomial 26, [7, 90, 82], ⟨239, true, (1949/6250)⟩⟩, ⟨.polynomial 27, [94, 3, 81], ⟨245, true, (1597/5000)⟩⟩, ⟨.polynomial 49, [63, 85, 6], ⟨347, false, (64057/100000)⟩⟩, ⟨.polynomial 29, [2, 62], ⟨123, true, (122803/1000000)⟩⟩, ⟨.polynomial 50, [27, 43], ⟨15, true, (6553/50000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (6553/50000)⟩, ⟨123, true, (122803/1000000)⟩, ⟨347, false, (64057/100000)⟩, ⟨245, true, (1597/5000)⟩, ⟨239, true, (1949/6250)⟩, ⟨49, true, (101009/250000)⟩, ⟨24, true, (397581/1000000)⟩, ⟨256, true, (667/5000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨15, true, (6553/50000)⟩, ⟨123, true, (122803/1000000)⟩, ⟨347, false, (64057/100000)⟩, ⟨245, true, (1597/5000)⟩, ⟨239, true, (1949/6250)⟩, ⟨49, true, (101009/250000)⟩, ⟨24, true, (397581/1000000)⟩, ⟨256, true, (667/5000)⟩, ⟨26, true, (211581/1000000)⟩, ⟨147, true, (5717/40000)⟩, ⟨129, true, (101407/1000000)⟩, ⟨149, true, (14069/100000)⟩, ⟨127, true, (54733/500000)⟩, ⟨234, true, (57419/500000)⟩, ⟨29, true, (59031/500000)⟩, ⟨37, true, (3997/31250)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (29989/100000)⟩, ⟨347, true, (29989/100000)⟩, ⟨259, true, (312201/1000000)⟩, ⟨247, false, (290071/500000)⟩, ⟨247, true, (80773/250000)⟩, ⟨16, true, (153311/500000)⟩, ⟨249, true, (90201/125000)⟩, ⟨236, true, (4987/50000)⟩, ⟨157, true, (106317/1000000)⟩, ⟨679, true, (60879/500000)⟩, ⟨267, true, (34273/250000)⟩, ⟨479, true, (203353/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨139, false, (77827597225619/125500000000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164560161149461/251000000000000)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨45, false, (164560161149461/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 28, 31, 32, 33, 35, 36, 40, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [49, 20], ⟨248, true, (120779/1000000)⟩⟩, ⟨.polynomial 32, [19, 36], ⟨357, true, (163801/1000000)⟩⟩, ⟨.polynomial 33, [2], ⟨13, true, (6553/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [48, 68, 75, 11, 17, 41], ⟨269, false, (62431/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [49, 69, 76, 12, 1, 5, 38], ⟨136, false, (303003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [50, 70, 77, 13, 10, 28], ⟨469, true, (151717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 4, 76, 21, 75, 22, 54], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [47, 60, 14, 72, 51, 49], ⟨56, false, (73141/125000)⟩⟩]
def state12 : List Endpoint := [⟨56, false, (73141/125000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨469, true, (151717/1000000)⟩, ⟨136, false, (303003/500000)⟩, ⟨269, false, (62431/100000)⟩, ⟨13, true, (6553/50000)⟩, ⟨357, true, (163801/1000000)⟩, ⟨248, true, (120779/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 17, 20, 29, 27, 60, 56], ⟨579, true, (128743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [29, 60, 36, 74, 28, 61, 0], ⟨569, true, (33467/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [48, 38, 73, 31, 23, 14], ⟨237, true, (63567/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [49, 39, 74, 32, 77, 21], ⟨127, true, (111017/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [49, 37, 0, 76, 36, 69, 29], ⟨367, true, (14607/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [42, 60, 40, 1, 36, 24, 7], ⟨479, true, (22871/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [43, 61, 41, 2, 33, 62, 4], ⟨579, true, (26541/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 41, 78, 42, 89, 37, 84], ⟨17, true, (62411/500000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (62411/500000)⟩, ⟨579, true, (26541/200000)⟩, ⟨479, true, (22871/100000)⟩, ⟨367, true, (14607/125000)⟩, ⟨127, true, (111017/1000000)⟩, ⟨237, true, (63567/500000)⟩, ⟨569, true, (33467/250000)⟩, ⟨579, true, (128743/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 69, 73, 76, 5, 37, 80], ⟨267, true, (36483/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [52, 70, 74, 77, 72, 3, 2], ⟨679, true, (6407/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 27, 74, 36, 93, 24, 92], ⟨27, true, (125317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [21, 70, 6, 79, 77, 73, 44], ⟨156, true, (171801/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [15, 67, 7, 76, 78, 0], ⟨157, true, (54293/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [52, 67, 71, 72, 34, 10, 88], ⟨236, true, (101823/1000000)⟩⟩, ⟨.polynomial 36, [73, 4], ⟨249, true, (72799/100000)⟩⟩, ⟨.polynomial 38, [94, 7, 32], ⟨14, true, (360747/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (360747/1000000)⟩, ⟨249, true, (72799/100000)⟩, ⟨236, true, (101823/1000000)⟩, ⟨157, true, (54293/500000)⟩, ⟨156, true, (171801/1000000)⟩, ⟨27, true, (125317/1000000)⟩, ⟨679, true, (6407/50000)⟩, ⟨267, true, (36483/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨14, true, (360747/1000000)⟩, ⟨249, true, (72799/100000)⟩, ⟨236, true, (101823/1000000)⟩, ⟨157, true, (54293/500000)⟩, ⟨27, true, (125317/1000000)⟩, ⟨679, true, (6407/50000)⟩, ⟨267, true, (36483/250000)⟩, ⟨17, true, (62411/500000)⟩, ⟨579, true, (26541/200000)⟩, ⟨479, true, (22871/100000)⟩, ⟨367, true, (14607/125000)⟩, ⟨237, true, (63567/500000)⟩, ⟨569, true, (33467/250000)⟩, ⟨56, false, (73141/125000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨269, false, (62431/100000)⟩, ⟨248, true, (120779/1000000)⟩, ⟨123, true, (122803/1000000)⟩, ⟨245, true, (1597/5000)⟩, ⟨24, true, (397581/1000000)⟩, ⟨147, true, (5717/40000)⟩, ⟨129, true, (101407/1000000)⟩, ⟨149, true, (14069/100000)⟩, ⟨234, true, (57419/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨139, false, (77827597225619/125500000000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 20, 23, 25, 27, 30, 33, 34, 35, 37, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [7, 57, 38], ⟨16, true, (155411/500000)⟩⟩, ⟨.polynomial 40, [12, 53, 46], ⟨239, true, (156567/500000)⟩⟩, ⟨.polynomial 41, [56, 8, 44], ⟨247, true, (82983/250000)⟩⟩, ⟨.polynomial 3, [35, 55, 12], ⟨247, false, (110957/200000)⟩⟩, ⟨.polynomial 3, [36, 1, 56], ⟨479, false, (451563/1000000)⟩⟩, ⟨.polynomial 42, [58, 57, 13], ⟨259, true, (63741/200000)⟩⟩, ⟨.polynomial 44, [52, 16, 44], ⟨136, true, (37857/125000)⟩⟩, ⟨.polynomial 45, [53, 52, 21], ⟨139, true, (300829/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (300829/1000000)⟩, ⟨136, true, (37857/125000)⟩, ⟨259, true, (63741/200000)⟩, ⟨479, false, (451563/1000000)⟩, ⟨247, false, (110957/200000)⟩, ⟨247, true, (82983/250000)⟩, ⟨239, true, (156567/500000)⟩, ⟨16, true, (155411/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [27, 29, 71, 9, 41], ⟨29, true, (123241/1000000)⟩⟩, ⟨.polynomial 7, [32, 3, 7, 27, 41], ⟨235, true, (19483/125000)⟩⟩, ⟨.polynomial 51, [33, 62, 8, 7, 42], ⟨237, true, (13077/100000)⟩⟩, ⟨.polynomial 46, [67, 12, 9, 27, 41], ⟨234, true, (15049/125000)⟩⟩, ⟨.polynomial 12, [12, 66, 73, 67, 48], ⟨146, true, (142161/1000000)⟩⟩, ⟨.polynomial 52, [1, 0, 67, 63, 46], ⟨346, true, (93163/1000000)⟩⟩, ⟨.polynomial 53, [68, 23, 15, 56, 10], ⟨469, true, (80187/500000)⟩⟩, ⟨.polynomial 54, [66, 37, 65, 58, 43], ⟨145, true, (125723/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (125723/1000000)⟩, ⟨469, true, (80187/500000)⟩, ⟨346, true, (93163/1000000)⟩, ⟨146, true, (142161/1000000)⟩, ⟨234, true, (15049/125000)⟩, ⟨237, true, (13077/100000)⟩, ⟨235, true, (19483/125000)⟩, ⟨29, true, (123241/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [66, 55, 8, 0, 41], ⟨149, true, (141973/1000000)⟩⟩, ⟨.polynomial 55, [14, 31, 69, 37, 12], ⟨127, true, (113843/1000000)⟩⟩, ⟨.polynomial 47, [9, 1, 76, 19, 52], ⟨129, true, (129/1250)⟩⟩, ⟨.polynomial 56, [7, 26, 69, 23, 36, 79, 52], ⟨37, true, (129399/1000000)⟩⟩, ⟨.polynomial 16, [7, 72, 58, 21, 62, 1, 35], ⟨147, true, (72497/500000)⟩⟩, ⟨.polynomial 17, [40, 68, 75, 83, 82, 11, 50], ⟨26, true, (109101/500000)⟩⟩, ⟨.polynomial 19, [10, 34, 23, 69, 20, 66, 50], ⟨256, true, (68401/500000)⟩⟩, ⟨.polynomial 22, [1, 84, 77], ⟨24, true, (202101/500000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (202101/500000)⟩, ⟨256, true, (68401/500000)⟩, ⟨26, true, (109101/500000)⟩, ⟨147, true, (72497/500000)⟩, ⟨37, true, (129399/1000000)⟩, ⟨129, true, (129/1250)⟩, ⟨127, true, (113843/1000000)⟩, ⟨149, true, (141973/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [84, 31, 3], ⟨14, true, (5669/15625)⟩⟩, ⟨.polynomial 26, [14, 77, 70], ⟨239, true, (31677/100000)⟩⟩, ⟨.polynomial 27, [80, 3, 70], ⟨245, true, (161401/500000)⟩⟩, ⟨.polynomial 57, [81, 59, 12], ⟨269, false, (623121/1000000)⟩⟩, ⟨.polynomial 58, [10, 34, 66], ⟨126, true, (14111/40000)⟩⟩, ⟨.polynomial 59, [15, 76, 73], ⟨345, true, (279163/1000000)⟩⟩, ⟨.polynomial 60, [16, 40, 72], ⟨347, true, (303019/1000000)⟩⟩, ⟨.polynomial 29, [5, 58], ⟨123, true, (15593/125000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (15593/125000)⟩, ⟨347, true, (303019/1000000)⟩, ⟨345, true, (279163/1000000)⟩, ⟨126, true, (14111/40000)⟩, ⟨269, false, (623121/1000000)⟩, ⟨245, true, (161401/500000)⟩, ⟨239, true, (31677/100000)⟩, ⟨14, true, (5669/15625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [31, 45], ⟨15, true, (1663/12500)⟩⟩, ⟨.polynomial 31, [73, 29], ⟨248, true, (25539/200000)⟩⟩, ⟨.polynomial 32, [3, 63], ⟨357, true, (16551/100000)⟩⟩, ⟨.polynomial 33, [2], ⟨13, true, (1663/12500)⟩⟩, ⟨.polynomial 34, [20], ⟨134, false, (874277/1000000)⟩⟩, ⟨.polynomial 35, [7], ⟨135, false, (720837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 92, 99, 16, 2, 6, 1], ⟨136, false, (301929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 93, 100, 17, 14, 94], ⟨146, true, (3561/25000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (3561/25000)⟩, ⟨136, false, (301929/500000)⟩, ⟨135, false, (720837/1000000)⟩, ⟨134, false, (874277/1000000)⟩, ⟨13, true, (1663/12500)⟩, ⟨357, true, (16551/100000)⟩, ⟨248, true, (25539/200000)⟩, ⟨15, true, (1663/12500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨146, true, (3561/25000)⟩, ⟨136, false, (301929/500000)⟩, ⟨135, false, (720837/1000000)⟩, ⟨134, false, (874277/1000000)⟩, ⟨357, true, (16551/100000)⟩, ⟨248, true, (25539/200000)⟩, ⟨347, true, (303019/1000000)⟩, ⟨126, true, (14111/40000)⟩, ⟨269, false, (623121/1000000)⟩, ⟨245, true, (161401/500000)⟩, ⟨239, true, (31677/100000)⟩, ⟨24, true, (202101/500000)⟩, ⟨147, true, (72497/500000)⟩, ⟨37, true, (129399/1000000)⟩, ⟨129, true, (129/1250)⟩, ⟨127, true, (113843/1000000)⟩, ⟨149, true, (141973/1000000)⟩, ⟨145, true, (125723/1000000)⟩, ⟨469, true, (80187/500000)⟩, ⟨234, true, (15049/125000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (37857/125000)⟩, ⟨259, true, (63741/200000)⟩, ⟨247, false, (110957/200000)⟩, ⟨247, true, (82983/250000)⟩, ⟨16, true, (155411/500000)⟩, ⟨249, true, (72799/100000)⟩, ⟨236, true, (101823/1000000)⟩, ⟨157, true, (54293/500000)⟩, ⟨679, true, (6407/50000)⟩, ⟨267, true, (36483/250000)⟩, ⟨579, true, (26541/200000)⟩, ⟨479, true, (22871/100000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (535767/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 9, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 28, 32, 33, 34, 36, 37, 39, 41, 42, 43, 45, 46, 48, 49, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 4, 65, 13, 64, 20, 46], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [41, 1, 8, 61, 20, 58], ⟨346, true, (93201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [25, 51, 32, 62, 24, 52, 33], ⟨569, true, (137491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [42, 35, 61, 27, 22, 13], ⟨237, true, (2074/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 32, 19, 63, 31, 58, 25], ⟨367, true, (4699/40000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [38, 50, 35, 20, 31, 21, 23], ⟨479, true, (29017/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [39, 51, 36, 21, 28, 52, 3], ⟨579, true, (13451/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [15, 36, 65, 37, 76, 32, 71], ⟨17, true, (125509/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (125509/1000000)⟩, ⟨579, true, (13451/100000)⟩, ⟨479, true, (29017/125000)⟩, ⟨367, true, (4699/40000)⟩, ⟨237, true, (2074/15625)⟩, ⟨569, true, (137491/1000000)⟩, ⟨346, true, (93201/1000000)⟩, ⟨179, true, (115051/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 59, 62, 6, 4, 32, 67], ⟨267, true, (5953/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [45, 60, 63, 7, 61, 3, 2], ⟨679, true, (64603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [13, 22, 63, 16, 13], ⟨347, false, (636283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [0, 60, 6, 9, 66, 28, 39], ⟨156, true, (174187/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 57, 7, 65, 67, 0], ⟨157, true, (109339/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [47, 57, 61, 62, 32, 9, 75], ⟨236, true, (103581/1000000)⟩⟩, ⟨.polynomial 36, [63, 4], ⟨249, true, (22783/31250)⟩⟩, ⟨.polynomial 38, [81, 7, 27], ⟨14, true, (363503/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (363503/1000000)⟩, ⟨249, true, (22783/31250)⟩, ⟨236, true, (103581/1000000)⟩, ⟨157, true, (109339/1000000)⟩, ⟨156, true, (174187/1000000)⟩, ⟨347, false, (636283/1000000)⟩, ⟨679, true, (64603/500000)⟩, ⟨267, true, (5953/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [8, 79, 61], ⟨16, true, (311509/1000000)⟩⟩, ⟨.polynomial 40, [13, 75, 69], ⟨239, true, (19921/62500)⟩⟩, ⟨.polynomial 41, [78, 9, 67], ⟨247, true, (13393/40000)⟩⟩, ⟨.polynomial 3, [58, 77, 13], ⟨247, false, (551359/1000000)⟩⟩, ⟨.polynomial 3, [59, 1, 78], ⟨479, false, (44867/100000)⟩⟩, ⟨.polynomial 42, [80, 79, 14], ⟨259, true, (32051/100000)⟩⟩, ⟨.polynomial 61, [20, 76, 73], ⟨345, true, (279201/1000000)⟩⟩, ⟨.polynomial 43, [21, 18, 72], ⟨347, true, (75919/250000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (75919/250000)⟩, ⟨345, true, (279201/1000000)⟩, ⟨259, true, (32051/100000)⟩, ⟨479, false, (44867/100000)⟩, ⟨247, false, (551359/1000000)⟩, ⟨247, true, (13393/40000)⟩, ⟨239, true, (19921/62500)⟩, ⟨16, true, (311509/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, true, (75919/250000)⟩, ⟨345, true, (279201/1000000)⟩, ⟨259, true, (32051/100000)⟩, ⟨479, false, (44867/100000)⟩, ⟨247, false, (551359/1000000)⟩, ⟨247, true, (13393/40000)⟩, ⟨239, true, (19921/62500)⟩, ⟨16, true, (311509/1000000)⟩, ⟨14, true, (363503/1000000)⟩, ⟨249, true, (22783/31250)⟩, ⟨236, true, (103581/1000000)⟩, ⟨157, true, (109339/1000000)⟩, ⟨679, true, (64603/500000)⟩, ⟨267, true, (5953/40000)⟩, ⟨17, true, (125509/1000000)⟩, ⟨579, true, (13451/100000)⟩, ⟨479, true, (29017/125000)⟩, ⟨367, true, (4699/40000)⟩, ⟨569, true, (137491/1000000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨135, false, (720837/1000000)⟩, ⟨248, true, (25539/200000)⟩, ⟨269, false, (623121/1000000)⟩, ⟨245, true, (161401/500000)⟩, ⟨24, true, (202101/500000)⟩, ⟨147, true, (72497/500000)⟩, ⟨129, true, (129/1250)⟩, ⟨149, true, (141973/1000000)⟩, ⟨234, true, (15049/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 23, 26, 29, 32, 33, 35, 36, 38, 40, 43, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 44, [46, 17, 39], ⟨136, true, (12139/40000)⟩⟩, ⟨.polynomial 45, [47, 46, 20], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 6, [26, 28, 63, 11, 37], ⟨29, true, (124947/1000000)⟩⟩, ⟨.polynomial 7, [31, 5, 9, 26, 37], ⟨235, true, (16141/100000)⟩⟩, ⟨.polynomial 51, [32, 54, 10, 9, 38], ⟨237, true, (33633/250000)⟩⟩, ⟨.polynomial 46, [59, 14, 11, 26, 37], ⟨234, true, (7737/62500)⟩⟩, ⟨.polynomial 12, [14, 58, 65, 59, 44], ⟨146, true, (142533/1000000)⟩⟩, ⟨.polynomial 52, [1, 0, 59, 56, 42], ⟨346, true, (93767/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (93767/1000000)⟩, ⟨146, true, (142533/1000000)⟩, ⟨234, true, (7737/62500)⟩, ⟨237, true, (33633/250000)⟩, ⟨235, true, (16141/100000)⟩, ⟨29, true, (124947/1000000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨136, true, (12139/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [60, 24, 17, 50, 12], ⟨469, true, (10133/62500)⟩⟩, ⟨.polynomial 54, [10, 36, 58, 52, 39], ⟨145, true, (126191/1000000)⟩⟩, ⟨.polynomial 14, [59, 50, 8, 0, 30], ⟨149, true, (889/6250)⟩⟩, ⟨.polynomial 55, [16, 30, 61, 36, 14], ⟨127, true, (14489/125000)⟩⟩, ⟨.polynomial 47, [9, 1, 68, 21, 48], ⟨129, true, (51827/500000)⟩⟩, ⟨.polynomial 16, [6, 63, 52, 22, 55, 0, 35], ⟨147, true, (145553/1000000)⟩⟩, ⟨.polynomial 17, [38, 61, 66, 74, 73, 10, 45], ⟨26, true, (220639/1000000)⟩⟩, ⟨.polynomial 62, [39, 61, 23, 10, 76, 15, 50], ⟨37, true, (65451/500000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (65451/500000)⟩, ⟨26, true, (220639/1000000)⟩, ⟨147, true, (145553/1000000)⟩, ⟨129, true, (51827/500000)⟩, ⟨127, true, (14489/125000)⟩, ⟨149, true, (889/6250)⟩, ⟨145, true, (126191/1000000)⟩, ⟨469, true, (10133/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [10, 34, 25, 63, 22, 60, 46], ⟨256, true, (17331/125000)⟩⟩, ⟨.polynomial 22, [2, 76, 69], ⟨24, true, (406639/1000000)⟩⟩, ⟨.polynomial 24, [76, 32, 4], ⟨14, true, (182031/500000)⟩⟩, ⟨.polynomial 26, [14, 69, 64], ⟨239, true, (80133/250000)⟩⟩, ⟨.polynomial 27, [72, 3, 64], ⟨245, true, (40581/125000)⟩⟩, ⟨.polynomial 57, [73, 55, 12], ⟨269, false, (621367/1000000)⟩⟩, ⟨.polynomial 58, [10, 35, 61], ⟨126, true, (357737/1000000)⟩⟩, ⟨.polynomial 59, [15, 70, 67], ⟨345, true, (279767/1000000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (279767/1000000)⟩, ⟨126, true, (357737/1000000)⟩, ⟨269, false, (621367/1000000)⟩, ⟨245, true, (40581/125000)⟩, ⟨239, true, (80133/250000)⟩, ⟨14, true, (182031/500000)⟩, ⟨24, true, (406639/1000000)⟩, ⟨256, true, (17331/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 60, [16, 41, 66], ⟨347, true, (152121/500000)⟩⟩, ⟨.polynomial 31, [66, 29], ⟨248, true, (128629/1000000)⟩⟩, ⟨.polynomial 32, [1, 57], ⟨357, true, (83089/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (720233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [66, 80, 87, 13, 9, 81], ⟨146, true, (8913/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 86, 13, 85, 27, 69], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [65, 1, 7, 82, 24, 79], ⟨346, true, (93777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [35, 73, 44, 83, 33, 74, 46], ⟨569, true, (17297/125000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (17297/125000)⟩, ⟨346, true, (93777/1000000)⟩, ⟨179, true, (4603/40000)⟩, ⟨146, true, (8913/62500)⟩, ⟨135, false, (720233/1000000)⟩, ⟨357, true, (83089/500000)⟩, ⟨248, true, (128629/1000000)⟩, ⟨347, true, (152121/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨569, true, (17297/125000)⟩, ⟨346, true, (93777/1000000)⟩, ⟨179, true, (4603/40000)⟩, ⟨135, false, (720233/1000000)⟩, ⟨248, true, (128629/1000000)⟩, ⟨269, false, (621367/1000000)⟩, ⟨245, true, (40581/125000)⟩, ⟨239, true, (80133/250000)⟩, ⟨24, true, (406639/1000000)⟩, ⟨147, true, (145553/1000000)⟩, ⟨129, true, (51827/500000)⟩, ⟨127, true, (14489/125000)⟩, ⟨149, true, (889/6250)⟩, ⟨469, true, (10133/62500)⟩, ⟨234, true, (7737/62500)⟩, ⟨136, true, (12139/40000)⟩, ⟨259, true, (32051/100000)⟩, ⟨247, true, (13393/40000)⟩, ⟨16, true, (311509/1000000)⟩, ⟨249, true, (22783/31250)⟩, ⟨236, true, (103581/1000000)⟩, ⟨157, true, (109339/1000000)⟩, ⟨679, true, (64603/500000)⟩, ⟨267, true, (5953/40000)⟩, ⟨479, true, (29017/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (10540586381/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 4, 6, 10, 11, 12, 14, 18, 19, 20, 21, 23, 26, 31, 34, 37, 39, 41, 42, 43, 44, 45, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [30, 24, 46, 17, 14, 7], ⟨237, true, (135579/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [30, 22, 12, 48, 21, 44, 16], ⟨367, true, (117781/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [27, 37, 25, 13, 21, 14, 15], ⟨479, true, (232857/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [28, 38, 26, 14, 19, 39, 3], ⟨579, true, (135087/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 26, 50, 27, 61, 22, 56], ⟨17, true, (15713/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [32, 45, 48, 6, 4, 22, 52], ⟨267, true, (74987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [33, 46, 49, 7, 47, 3, 2], ⟨679, true, (129519/1000000)⟩⟩, ⟨.polynomial 36, [45, 0], ⟨249, true, (729369/1000000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (729369/1000000)⟩, ⟨679, true, (129519/1000000)⟩, ⟨267, true, (74987/500000)⟩, ⟨17, true, (15713/125000)⟩, ⟨579, true, (135087/1000000)⟩, ⟨479, true, (232857/1000000)⟩, ⟨367, true, (117781/1000000)⟩, ⟨237, true, (135579/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [62, 3, 17], ⟨14, true, (364257/1000000)⟩⟩, ⟨.polynomial 39, [4, 60, 44], ⟨16, true, (38963/125000)⟩⟩, ⟨.polynomial 40, [9, 56, 51], ⟨239, true, (321579/1000000)⟩⟩, ⟨.polynomial 41, [59, 5, 49], ⟨247, true, (167987/500000)⟩⟩, ⟨.polynomial 3, [42, 58, 9], ⟨247, false, (275319/500000)⟩⟩, ⟨.polynomial 3, [43, 1, 59], ⟨479, false, (447521/1000000)⟩⟩, ⟨.polynomial 42, [61, 60, 10], ⟨259, true, (321087/1000000)⟩⟩, ⟨.polynomial 61, [16, 58, 55], ⟨345, true, (279777/1000000)⟩⟩]
def state28 : List Endpoint := [⟨345, true, (279777/1000000)⟩, ⟨259, true, (321087/1000000)⟩, ⟨479, false, (447521/1000000)⟩, ⟨247, false, (275319/500000)⟩, ⟨247, true, (167987/500000)⟩, ⟨239, true, (321579/1000000)⟩, ⟨16, true, (38963/125000)⟩, ⟨14, true, (364257/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 43, [17, 14, 54], ⟨347, true, (152279/500000)⟩⟩, ⟨.polynomial 45, [59, 58, 19], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 6, [26, 28, 75, 10, 49], ⟨29, true, (62739/500000)⟩⟩, ⟨.polynomial 7, [33, 4, 8, 25, 49], ⟨235, true, (164459/1000000)⟩⟩, ⟨.polynomial 51, [34, 66, 9, 8, 50], ⟨237, true, (136401/1000000)⟩⟩, ⟨.polynomial 46, [71, 13, 10, 25, 49], ⟨234, true, (62291/500000)⟩⟩, ⟨.polynomial 12, [13, 70, 77, 71, 56], ⟨146, true, (71317/500000)⟩⟩, ⟨.polynomial 52, [1, 0, 71, 68, 54], ⟨346, true, (9391/100000)⟩⟩]
def state29 : List Endpoint := [⟨346, true, (9391/100000)⟩, ⟨146, true, (71317/500000)⟩, ⟨234, true, (62291/500000)⟩, ⟨237, true, (136401/1000000)⟩, ⟨235, true, (164459/1000000)⟩, ⟨29, true, (62739/500000)⟩, ⟨139, true, (12043/40000)⟩, ⟨347, true, (152279/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [72, 21, 16, 62, 11], ⟨469, true, (32503/200000)⟩⟩, ⟨.polynomial 54, [9, 37, 70, 64, 51], ⟨145, true, (126381/1000000)⟩⟩, ⟨.polynomial 14, [71, 62, 8, 0, 29], ⟨149, true, (142443/1000000)⟩⟩, ⟨.polynomial 55, [15, 29, 73, 36, 13], ⟨127, true, (116639/1000000)⟩⟩, ⟨.polynomial 47, [9, 1, 80, 20, 60], ⟨129, true, (103811/1000000)⟩⟩, ⟨.polynomial 16, [6, 75, 64, 21, 67, 0, 34], ⟨147, true, (2921/20000)⟩⟩, ⟨.polynomial 17, [38, 73, 78, 86, 85, 10, 57], ⟨26, true, (110869/500000)⟩⟩, ⟨.polynomial 62, [39, 73, 22, 10, 88, 14, 62], ⟨37, true, (132147/1000000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (132147/1000000)⟩, ⟨26, true, (110869/500000)⟩, ⟨147, true, (2921/20000)⟩, ⟨129, true, (103811/1000000)⟩, ⟨127, true, (116639/1000000)⟩, ⟨149, true, (142443/1000000)⟩, ⟨145, true, (126381/1000000)⟩, ⟨469, true, (32503/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (132147/1000000)⟩, ⟨26, true, (110869/500000)⟩, ⟨147, true, (2921/20000)⟩, ⟨129, true, (103811/1000000)⟩, ⟨127, true, (116639/1000000)⟩, ⟨149, true, (142443/1000000)⟩, ⟨469, true, (32503/200000)⟩, ⟨346, true, (9391/100000)⟩, ⟨234, true, (62291/500000)⟩, ⟨237, true, (136401/1000000)⟩, ⟨139, true, (12043/40000)⟩, ⟨259, true, (321087/1000000)⟩, ⟨247, false, (275319/500000)⟩, ⟨247, true, (167987/500000)⟩, ⟨239, true, (321579/1000000)⟩, ⟨16, true, (38963/125000)⟩, ⟨249, true, (729369/1000000)⟩, ⟨679, true, (129519/1000000)⟩, ⟨267, true, (74987/500000)⟩, ⟨17, true, (15713/125000)⟩, ⟨579, true, (135087/1000000)⟩, ⟨479, true, (232857/1000000)⟩, ⟨367, true, (117781/1000000)⟩, ⟨569, true, (17297/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [8, 23, 16, 41, 14, 38, 25], ⟨256, true, (34817/250000)⟩⟩, ⟨.polynomial 22, [2, 54, 47], ⟨24, true, (203869/500000)⟩⟩, ⟨.polynomial 24, [54, 21, 4], ⟨14, true, (182377/500000)⟩⟩, ⟨.polynomial 26, [12, 47, 42], ⟨239, true, (322401/1000000)⟩⟩, ⟨.polynomial 27, [50, 3, 42], ⟨245, true, (81317/250000)⟩⟩, ⟨.polynomial 57, [51, 33, 11], ⟨269, false, (31049/50000)⟩⟩, ⟨.polynomial 58, [10, 24, 39], ⟨126, true, (359613/1000000)⟩⟩, ⟨.polynomial 59, [14, 48, 45], ⟨345, true, (27991/100000)⟩⟩]
def state31 : List Endpoint := [⟨345, true, (27991/100000)⟩, ⟨126, true, (359613/1000000)⟩, ⟨269, false, (31049/50000)⟩, ⟨245, true, (81317/250000)⟩, ⟨239, true, (322401/1000000)⟩, ⟨14, true, (182377/500000)⟩, ⟨24, true, (203869/500000)⟩, ⟨256, true, (34817/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [15, 30, 44], ⟨347, true, (304691/1000000)⟩⟩, ⟨.polynomial 31, [44, 21], ⟨248, true, (64413/500000)⟩⟩, ⟨.polynomial 32, [1, 36], ⟨357, true, (166423/1000000)⟩⟩, ⟨.polynomial 35, [3], ⟨135, false, (72009/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [44, 58, 65, 13, 9, 59], ⟨146, true, (142701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 2, 64, 13, 63, 23, 47], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [43, 1, 7, 60, 22, 57], ⟨346, true, (93919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 51, 33, 61, 26, 52, 35], ⟨569, true, (138631/1000000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (138631/1000000)⟩, ⟨346, true, (93919/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨146, true, (142701/1000000)⟩, ⟨135, false, (72009/100000)⟩, ⟨357, true, (166423/1000000)⟩, ⟨248, true, (64413/500000)⟩, ⟨347, true, (304691/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [44, 37, 60, 29, 24, 12], ⟨237, true, (171/1250)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [41, 50, 35, 21, 33, 22, 23], ⟨479, true, (233133/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [42, 51, 36, 22, 29, 52, 2], ⟨579, true, (135273/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 36, 63, 37, 74, 34, 69], ⟨17, true, (125753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [46, 58, 61, 5, 3, 33, 65], ⟨267, true, (150449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [47, 59, 62, 6, 60, 3, 2], ⟨679, true, (1037/8000)⟩⟩, ⟨.polynomial 36, [58, 0], ⟨249, true, (29179/40000)⟩⟩, ⟨.polynomial 38, [75, 3, 25], ⟨14, true, (364803/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (364803/1000000)⟩, ⟨249, true, (29179/40000)⟩, ⟨679, true, (1037/8000)⟩, ⟨267, true, (150449/1000000)⟩, ⟨17, true, (125753/1000000)⟩, ⟨579, true, (135273/1000000)⟩, ⟨479, true, (233133/1000000)⟩, ⟨237, true, (171/1250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [4, 73, 57], ⟨16, true, (311753/1000000)⟩⟩, ⟨.polynomial 40, [8, 69, 64], ⟨239, true, (807/2500)⟩⟩, ⟨.polynomial 41, [72, 5, 62], ⟨247, true, (336449/1000000)⟩⟩, ⟨.polynomial 3, [55, 71, 9], ⟨247, false, (275181/500000)⟩⟩, ⟨.polynomial 3, [56, 1, 72], ⟨479, false, (223523/500000)⟩⟩, ⟨.polynomial 42, [74, 73, 10], ⟨259, true, (321273/1000000)⟩⟩, ⟨.polynomial 45, [70, 69, 16], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 6, [29, 34, 86, 8, 60], ⟨29, true, (31423/250000)⟩⟩]
def state34 : List Endpoint := [⟨29, true, (31423/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨259, true, (321273/1000000)⟩, ⟨479, false, (223523/500000)⟩, ⟨247, false, (275181/500000)⟩, ⟨247, true, (336449/1000000)⟩, ⟨239, true, (807/2500)⟩, ⟨16, true, (311753/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨29, true, (31423/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨259, true, (321273/1000000)⟩, ⟨479, false, (223523/500000)⟩, ⟨247, false, (275181/500000)⟩, ⟨247, true, (336449/1000000)⟩, ⟨239, true, (807/2500)⟩, ⟨16, true, (311753/1000000)⟩, ⟨14, true, (364803/1000000)⟩, ⟨249, true, (29179/40000)⟩, ⟨679, true, (1037/8000)⟩, ⟨267, true, (150449/1000000)⟩, ⟨17, true, (125753/1000000)⟩, ⟨579, true, (135273/1000000)⟩, ⟨479, true, (233133/1000000)⟩, ⟨569, true, (138631/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨135, false, (72009/100000)⟩, ⟨248, true, (64413/500000)⟩, ⟨269, false, (31049/50000)⟩, ⟨245, true, (81317/250000)⟩, ⟨24, true, (203869/500000)⟩, ⟨147, true, (2921/20000)⟩, ⟨149, true, (142443/1000000)⟩, ⟨234, true, (62291/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 26, 27, 30, 34, 37, 40, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 7, [24, 2, 6, 20, 29], ⟨235, true, (10341/62500)⟩⟩, ⟨.polynomial 51, [25, 44, 7, 6, 30], ⟨237, true, (137127/1000000)⟩⟩, ⟨.polynomial 46, [49, 11, 8, 20, 30], ⟨234, true, (24969/200000)⟩⟩, ⟨.polynomial 12, [11, 48, 54, 49, 35], ⟨146, true, (35677/250000)⟩⟩, ⟨.polynomial 52, [1, 0, 49, 46, 34], ⟨346, true, (93963/1000000)⟩⟩, ⟨.polynomial 63, [25, 28, 51, 42, 34], ⟨145, true, (126497/1000000)⟩⟩, ⟨.polynomial 53, [51, 20, 15, 42, 10], ⟨469, true, (162661/1000000)⟩⟩, ⟨.polynomial 14, [49, 41, 8, 1, 24], ⟨149, true, (3563/25000)⟩⟩]
def state35 : List Endpoint := [⟨149, true, (3563/25000)⟩, ⟨469, true, (162661/1000000)⟩, ⟨145, true, (126497/1000000)⟩, ⟨346, true, (93963/1000000)⟩, ⟨146, true, (35677/250000)⟩, ⟨234, true, (24969/200000)⟩, ⟨237, true, (137127/1000000)⟩, ⟨235, true, (10341/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [13, 24, 51, 30, 11], ⟨127, true, (11699/100000)⟩⟩, ⟨.polynomial 47, [9, 1, 58, 18, 40], ⟨129, true, (1623/15625)⟩⟩, ⟨.polynomial 16, [6, 53, 43, 19, 46, 0, 29], ⟨147, true, (146177/1000000)⟩⟩, ⟨.polynomial 17, [32, 51, 56, 63, 62, 10, 38], ⟨26, true, (111079/500000)⟩⟩, ⟨.polynomial 19, [9, 27, 21, 52, 18, 50, 38], ⟨256, true, (139501/1000000)⟩⟩, ⟨.polynomial 22, [1, 64, 58], ⟨24, true, (204079/500000)⟩⟩, ⟨.polynomial 24, [64, 26, 3], ⟨14, true, (36493/100000)⟩⟩, ⟨.polynomial 26, [13, 58, 54], ⟨239, true, (323127/1000000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (323127/1000000)⟩, ⟨14, true, (36493/100000)⟩, ⟨24, true, (204079/500000)⟩, ⟨256, true, (139501/1000000)⟩, ⟨26, true, (111079/500000)⟩, ⟨147, true, (146177/1000000)⟩, ⟨129, true, (1623/15625)⟩, ⟨127, true, (11699/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [61, 3, 54], ⟨245, true, (325501/1000000)⟩⟩, ⟨.polynomial 57, [62, 46, 10], ⟨269, false, (310417/500000)⟩⟩, ⟨.polynomial 58, [9, 29, 51], ⟨126, true, (360439/1000000)⟩⟩, ⟨.polynomial 59, [14, 59, 57], ⟨345, true, (279963/1000000)⟩⟩, ⟨.polynomial 31, [55, 24], ⟨248, true, (128901/1000000)⟩⟩, ⟨.polynomial 35, [1], ⟨135, false, (720037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [54, 67, 73, 10, 7, 68], ⟨146, true, (5709/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [53, 0, 4, 68, 20, 65], ⟨346, true, (18793/200000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (18793/200000)⟩, ⟨146, true, (5709/40000)⟩, ⟨135, false, (720037/1000000)⟩, ⟨248, true, (128901/1000000)⟩, ⟨345, true, (279963/1000000)⟩, ⟨126, true, (360439/1000000)⟩, ⟨269, false, (310417/500000)⟩, ⟨245, true, (325501/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [28, 60, 35, 69, 26, 61, 37], ⟨569, true, (34679/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [54, 39, 68, 30, 22, 9], ⟨237, true, (137281/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [51, 59, 37, 17, 35, 18, 19], ⟨479, true, (116619/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [52, 60, 38, 18, 29, 61, 2], ⟨579, true, (67671/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 38, 71, 39, 81, 35, 77], ⟨17, true, (15721/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [56, 67, 69, 5, 3, 34, 73], ⟨267, true, (150641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [57, 68, 70, 6, 69, 3, 2], ⟨679, true, (2026/15625)⟩⟩, ⟨.polynomial 36, [67, 0], ⟨249, true, (364757/500000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (364757/500000)⟩, ⟨679, true, (2026/15625)⟩, ⟨267, true, (150641/1000000)⟩, ⟨17, true, (15721/125000)⟩, ⟨579, true, (67671/500000)⟩, ⟨479, true, (116619/500000)⟩, ⟨237, true, (137281/1000000)⟩, ⟨569, true, (34679/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨249, true, (364757/500000)⟩, ⟨679, true, (2026/15625)⟩, ⟨267, true, (150641/1000000)⟩, ⟨17, true, (15721/125000)⟩, ⟨579, true, (67671/500000)⟩, ⟨479, true, (116619/500000)⟩, ⟨237, true, (137281/1000000)⟩, ⟨569, true, (34679/250000)⟩, ⟨135, false, (720037/1000000)⟩, ⟨248, true, (128901/1000000)⟩, ⟨269, false, (310417/500000)⟩, ⟨245, true, (325501/1000000)⟩, ⟨24, true, (204079/500000)⟩, ⟨147, true, (146177/1000000)⟩, ⟨129, true, (1623/15625)⟩, ⟨149, true, (3563/25000)⟩, ⟨234, true, (24969/200000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 18, 21, 22, 24, 29, 33, 48, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [44, 3, 13], ⟨14, true, (72989/200000)⟩⟩, ⟨.polynomial 39, [4, 43, 28], ⟨16, true, (38971/125000)⟩⟩, ⟨.polynomial 40, [8, 39, 35], ⟨239, true, (323281/1000000)⟩⟩, ⟨.polynomial 41, [42, 5, 33], ⟨247, true, (336641/1000000)⟩⟩, ⟨.polynomial 3, [27, 41, 9], ⟨247, false, (550257/1000000)⟩⟩, ⟨.polynomial 3, [28, 1, 42], ⟨479, false, (223427/500000)⟩⟩, ⟨.polynomial 42, [44, 43, 10], ⟨259, true, (160671/500000)⟩⟩, ⟨.polynomial 6, [19, 21, 54, 7, 31], ⟨29, true, (62887/500000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (62887/500000)⟩, ⟨259, true, (160671/500000)⟩, ⟨479, false, (223427/500000)⟩, ⟨247, false, (550257/1000000)⟩, ⟨247, true, (336641/1000000)⟩, ⟨239, true, (323281/1000000)⟩, ⟨16, true, (38971/125000)⟩, ⟨14, true, (72989/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 7, [24, 1, 5, 19, 31], ⟨235, true, (82913/500000)⟩⟩, ⟨.polynomial 51, [25, 46, 6, 5, 32], ⟨237, true, (137411/1000000)⟩⟩, ⟨.polynomial 46, [51, 10, 7, 19, 32], ⟨234, true, (124947/1000000)⟩⟩, ⟨.polynomial 12, [10, 50, 56, 51, 37], ⟨146, true, (142727/1000000)⟩⟩, ⟨.polynomial 52, [1, 0, 51, 48, 36], ⟨346, true, (46991/500000)⟩⟩, ⟨.polynomial 63, [24, 28, 53, 44, 36], ⟨145, true, (126563/1000000)⟩⟩, ⟨.polynomial 53, [53, 19, 14, 44, 9], ⟨469, true, (40679/250000)⟩⟩, ⟨.polynomial 14, [51, 43, 32, 1, 23], ⟨149, true, (71279/500000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (71279/500000)⟩, ⟨469, true, (40679/250000)⟩, ⟨145, true, (126563/1000000)⟩, ⟨346, true, (46991/500000)⟩, ⟨146, true, (142727/1000000)⟩, ⟨234, true, (124947/1000000)⟩, ⟨237, true, (137411/1000000)⟩, ⟨235, true, (82913/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 55, [12, 34, 53, 29, 10], ⟨127, true, (29279/250000)⟩⟩, ⟨.polynomial 47, [9, 1, 60, 17, 42], ⟨129, true, (12987/125000)⟩⟩, ⟨.polynomial 16, [6, 55, 45, 18, 48, 0, 28], ⟨147, true, (146223/1000000)⟩⟩, ⟨.polynomial 17, [31, 53, 58, 65, 64, 10, 40], ⟨26, true, (55579/250000)⟩⟩, ⟨.polynomial 19, [9, 27, 20, 54, 17, 52, 40], ⟨256, true, (139589/1000000)⟩⟩, ⟨.polynomial 22, [1, 66, 60], ⟨24, true, (102079/250000)⟩⟩, ⟨.polynomial 24, [66, 25, 3], ⟨14, true, (364991/1000000)⟩⟩, ⟨.polynomial 26, [13, 60, 56], ⟨239, true, (323411/1000000)⟩⟩]
def state41 : List Endpoint := [⟨239, true, (323411/1000000)⟩, ⟨14, true, (364991/1000000)⟩, ⟨24, true, (102079/250000)⟩, ⟨256, true, (139589/1000000)⟩, ⟨26, true, (55579/250000)⟩, ⟨147, true, (146223/1000000)⟩, ⟨129, true, (12987/125000)⟩, ⟨127, true, (29279/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 27, [63, 3, 56], ⟨245, true, (325589/1000000)⟩⟩, ⟨.polynomial 57, [64, 48, 10], ⟨269, false, (620779/1000000)⟩⟩, ⟨.polynomial 58, [9, 28, 53], ⟨126, true, (360757/1000000)⟩⟩, ⟨.polynomial 59, [14, 61, 59], ⟨345, true, (139991/500000)⟩⟩, ⟨.polynomial 31, [57, 23], ⟨248, true, (128929/1000000)⟩⟩, ⟨.polynomial 35, [1], ⟨135, false, (360009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [56, 69, 75, 10, 7, 70], ⟨146, true, (142733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 0, 4, 70, 20, 67], ⟨346, true, (93983/1000000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (93983/1000000)⟩, ⟨146, true, (142733/1000000)⟩, ⟨135, false, (360009/500000)⟩, ⟨248, true, (128929/1000000)⟩, ⟨345, true, (139991/500000)⟩, ⟨126, true, (360757/1000000)⟩, ⟨269, false, (620779/1000000)⟩, ⟨245, true, (325589/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 62, 34, 71, 25, 63, 36], ⟨569, true, (34687/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 38, 70, 29, 22, 9], ⟨237, true, (2148/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [53, 61, 36, 17, 34, 18, 19], ⟨479, true, (58321/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [54, 62, 37, 18, 28, 63, 2], ⟨579, true, (135367/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 37, 73, 38, 83, 34, 79], ⟨17, true, (62887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 69, 71, 5, 3, 33, 75], ⟨267, true, (150717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [59, 70, 72, 6, 71, 3, 2], ⟨679, true, (1621/12500)⟩⟩, ⟨.polynomial 36, [69, 0], ⟨249, true, (72953/100000)⟩⟩]
def state43 : List Endpoint := [⟨249, true, (72953/100000)⟩, ⟨679, true, (1621/12500)⟩, ⟨267, true, (150717/1000000)⟩, ⟨17, true, (62887/500000)⟩, ⟨579, true, (135367/1000000)⟩, ⟨479, true, (58321/250000)⟩, ⟨237, true, (2148/15625)⟩, ⟨569, true, (34687/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨249, true, (72953/100000)⟩, ⟨679, true, (1621/12500)⟩, ⟨267, true, (150717/1000000)⟩, ⟨17, true, (62887/500000)⟩, ⟨579, true, (135367/1000000)⟩, ⟨479, true, (58321/250000)⟩, ⟨237, true, (2148/15625)⟩, ⟨569, true, (34687/250000)⟩, ⟨135, false, (360009/500000)⟩, ⟨248, true, (128929/1000000)⟩, ⟨269, false, (620779/1000000)⟩, ⟨245, true, (325589/1000000)⟩, ⟨24, true, (102079/250000)⟩, ⟨147, true, (146223/1000000)⟩, ⟨129, true, (12987/125000)⟩, ⟨149, true, (71279/500000)⟩, ⟨234, true, (124947/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 18, 21, 22, 24, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 38, [44, 3, 13], ⟨14, true, (364997/1000000)⟩⟩, ⟨.polynomial 39, [4, 43, 28], ⟨16, true, (155887/500000)⟩⟩, ⟨.polynomial 40, [8, 39, 35], ⟨239, true, (20217/62500)⟩⟩, ⟨.polynomial 41, [42, 5, 33], ⟨247, true, (336717/1000000)⟩⟩, ⟨.polynomial 3, [27, 41, 9], ⟨247, false, (550211/1000000)⟩⟩, ⟨.polynomial 3, [28, 1, 42], ⟨479, false, (223389/500000)⟩⟩, ⟨.polynomial 42, [44, 43, 10], ⟨259, true, (321367/1000000)⟩⟩, ⟨.polynomial 6, [19, 21, 54, 7, 31], ⟨29, true, (62903/500000)⟩⟩]
def state44 : List Endpoint := [⟨29, true, (62903/500000)⟩, ⟨259, true, (321367/1000000)⟩, ⟨479, false, (223389/500000)⟩, ⟨247, false, (550211/1000000)⟩, ⟨247, true, (336717/1000000)⟩, ⟨239, true, (20217/62500)⟩, ⟨16, true, (155887/500000)⟩, ⟨14, true, (364997/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 7, [24, 1, 5, 19, 31], ⟨235, true, (165971/1000000)⟩⟩, ⟨.polynomial 51, [25, 46, 6, 5, 32], ⟨237, true, (137523/1000000)⟩⟩, ⟨.polynomial 46, [51, 10, 7, 19, 32], ⟨234, true, (124987/1000000)⟩⟩, ⟨.polynomial 12, [10, 50, 56, 51, 37], ⟨146, true, (71367/500000)⟩⟩, ⟨.polynomial 52, [1, 0, 51, 48, 36], ⟨346, true, (9399/100000)⟩⟩, ⟨.polynomial 63, [24, 28, 53, 44, 36], ⟨145, true, (1978/15625)⟩⟩, ⟨.polynomial 53, [53, 19, 14, 44, 9], ⟨469, true, (8137/50000)⟩⟩, ⟨.polynomial 14, [51, 43, 32, 1, 23], ⟨149, true, (71287/500000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (71287/500000)⟩, ⟨469, true, (8137/50000)⟩, ⟨145, true, (1978/15625)⟩, ⟨346, true, (9399/100000)⟩, ⟨146, true, (71367/500000)⟩, ⟨234, true, (124987/1000000)⟩, ⟨237, true, (137523/1000000)⟩, ⟨235, true, (165971/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [12, 34, 53, 29, 10], ⟨127, true, (23433/200000)⟩⟩, ⟨.polynomial 47, [9, 1, 60, 17, 42], ⟨129, true, (51953/500000)⟩⟩, ⟨.polynomial 16, [6, 55, 45, 18, 48, 0, 28], ⟨147, true, (146241/1000000)⟩⟩, ⟨.polynomial 17, [31, 53, 58, 65, 64, 10, 40], ⟨26, true, (222377/1000000)⟩⟩, ⟨.polynomial 19, [9, 27, 20, 54, 17, 52, 40], ⟨256, true, (17453/125000)⟩⟩, ⟨.polynomial 22, [1, 66, 60], ⟨24, true, (408377/1000000)⟩⟩, ⟨.polynomial 26, [12, 59, 55], ⟨239, true, (323523/1000000)⟩⟩, ⟨.polynomial 27, [62, 2, 55], ⟨245, true, (40703/125000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (40703/125000)⟩, ⟨239, true, (323523/1000000)⟩, ⟨24, true, (408377/1000000)⟩, ⟨256, true, (17453/125000)⟩, ⟨26, true, (222377/1000000)⟩, ⟨147, true, (146241/1000000)⟩, ⟨129, true, (51953/500000)⟩, ⟨127, true, (23433/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 57, [63, 47, 9], ⟨269, false, (124151/200000)⟩⟩, ⟨.polynomial 59, [12, 59, 57], ⟨345, true, (27999/100000)⟩⟩, ⟨.polynomial 31, [55, 21], ⟨248, true, (64471/500000)⟩⟩, ⟨.polynomial 35, [1], ⟨135, false, (72001/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [23, 58, 30, 67, 21, 59, 32], ⟨569, true, (138761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [52, 34, 66, 25, 18, 6], ⟨237, true, (137547/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [49, 57, 32, 13, 30, 14, 15], ⟨479, true, (233303/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [50, 58, 33, 14, 24, 59, 2], ⟨579, true, (135377/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (135377/1000000)⟩, ⟨479, true, (233303/1000000)⟩, ⟨237, true, (137547/1000000)⟩, ⟨569, true, (138761/1000000)⟩, ⟨135, false, (72001/100000)⟩, ⟨248, true, (64471/500000)⟩, ⟨345, true, (27999/100000)⟩, ⟨269, false, (124151/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (135377/1000000)⟩, ⟨479, true, (233303/1000000)⟩, ⟨237, true, (137547/1000000)⟩, ⟨569, true, (138761/1000000)⟩, ⟨135, false, (72001/100000)⟩, ⟨248, true, (64471/500000)⟩, ⟨269, false, (124151/200000)⟩, ⟨245, true, (40703/125000)⟩, ⟨24, true, (408377/1000000)⟩, ⟨147, true, (146241/1000000)⟩, ⟨129, true, (51953/500000)⟩, ⟨149, true, (71287/500000)⟩, ⟨346, true, (9399/100000)⟩, ⟨234, true, (124987/1000000)⟩, ⟨247, true, (336717/1000000)⟩, ⟨16, true, (155887/500000)⟩, ⟨679, true, (1621/12500)⟩, ⟨267, true, (150717/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (52012196973/63001000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (535767/1000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 10, 13, 14, 16, 19, 21, 28, 30, 33, 34, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 16, 37, 17, 47, 15, 43], ⟨17, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [23, 33, 35, 13, 3, 15, 39], ⟨267, true, (37687/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [24, 34, 36, 14, 35, 3, 2], ⟨679, true, (64843/500000)⟩⟩, ⟨.polynomial 36, [33, 0], ⟨249, true, (11399/15625)⟩⟩, ⟨.polynomial 38, [48, 3, 13], ⟨14, true, (365017/1000000)⟩⟩, ⟨.polynomial 39, [4, 47, 33], ⟨16, true, (9743/31250)⟩⟩, ⟨.polynomial 40, [8, 43, 39], ⟨239, true, (323547/1000000)⟩⟩, ⟨.polynomial 41, [46, 5, 37], ⟨247, true, (84187/250000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (84187/250000)⟩, ⟨239, true, (323547/1000000)⟩, ⟨16, true, (9743/31250)⟩, ⟨14, true, (365017/1000000)⟩, ⟨249, true, (11399/15625)⟩, ⟨679, true, (64843/500000)⟩, ⟨267, true, (37687/250000)⟩, ⟨17, true, (7861/62500)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [32, 45, 9], ⟨247, false, (34387/62500)⟩⟩, ⟨.polynomial 3, [33, 1, 46], ⟨479, false, (446747/1000000)⟩⟩, ⟨.polynomial 42, [48, 47, 10], ⟨259, true, (321377/1000000)⟩⟩, ⟨.polynomial 6, [19, 21, 58, 7, 36], ⟨29, true, (125819/1000000)⟩⟩, ⟨.polynomial 7, [25, 1, 5, 19, 36], ⟨235, true, (41507/250000)⟩⟩, ⟨.polynomial 51, [26, 50, 6, 5, 37], ⟨237, true, (4299/31250)⟩⟩, ⟨.polynomial 46, [55, 10, 7, 19, 37], ⟨234, true, (31251/250000)⟩⟩, ⟨.polynomial 12, [10, 54, 60, 55, 42], ⟨146, true, (142737/1000000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (142737/1000000)⟩, ⟨234, true, (31251/250000)⟩, ⟨237, true, (4299/31250)⟩, ⟨235, true, (41507/250000)⟩, ⟨29, true, (125819/1000000)⟩, ⟨259, true, (321377/1000000)⟩, ⟨479, false, (446747/1000000)⟩, ⟨247, false, (34387/62500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [1, 0, 55, 52, 41], ⟨346, true, (93993/1000000)⟩⟩, ⟨.polynomial 63, [24, 28, 57, 48, 41], ⟨145, true, (126603/1000000)⟩⟩, ⟨.polynomial 53, [57, 19, 14, 48, 9], ⟨469, true, (651/4000)⟩⟩, ⟨.polynomial 14, [55, 48, 37, 1, 23], ⟨149, true, (7129/50000)⟩⟩, ⟨.polynomial 55, [12, 39, 57, 29, 10], ⟨127, true, (23437/200000)⟩⟩, ⟨.polynomial 47, [9, 1, 64, 17, 47], ⟨129, true, (10391/100000)⟩⟩, ⟨.polynomial 16, [6, 59, 50, 18, 52, 0, 28], ⟨147, true, (146249/1000000)⟩⟩, ⟨.polynomial 17, [31, 57, 62, 69, 68, 10, 45], ⟨26, true, (222401/1000000)⟩⟩]
def state50 : List Endpoint := [⟨26, true, (222401/1000000)⟩, ⟨147, true, (146249/1000000)⟩, ⟨129, true, (10391/100000)⟩, ⟨127, true, (23437/200000)⟩, ⟨149, true, (7129/50000)⟩, ⟨469, true, (651/4000)⟩, ⟨145, true, (126603/1000000)⟩, ⟨346, true, (93993/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 19, [9, 27, 20, 58, 17, 56, 45], ⟨256, true, (69819/500000)⟩⟩, ⟨.polynomial 22, [1, 70, 64], ⟨24, true, (408401/1000000)⟩⟩, ⟨.polynomial 24, [70, 25, 3], ⟨14, true, (14601/40000)⟩⟩, ⟨.polynomial 26, [13, 64, 60], ⟨239, true, (20223/62500)⟩⟩, ⟨.polynomial 27, [67, 3, 60], ⟨245, true, (162819/500000)⟩⟩, ⟨.polynomial 57, [68, 53, 10], ⟨269, false, (124149/200000)⟩⟩, ⟨.polynomial 59, [13, 64, 62], ⟨345, true, (279993/1000000)⟩⟩, ⟨.polynomial 35, [0], ⟨135, false, (720007/1000000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (720007/1000000)⟩, ⟨345, true, (279993/1000000)⟩, ⟨269, false, (124149/200000)⟩, ⟨245, true, (162819/500000)⟩, ⟨239, true, (20223/62500)⟩, ⟨14, true, (14601/40000)⟩, ⟨24, true, (408401/1000000)⟩, ⟨256, true, (69819/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨135, false, (720007/1000000)⟩, ⟨269, false, (124149/200000)⟩, ⟨245, true, (162819/500000)⟩, ⟨239, true, (20223/62500)⟩, ⟨14, true, (14601/40000)⟩, ⟨24, true, (408401/1000000)⟩, ⟨26, true, (222401/1000000)⟩, ⟨129, true, (10391/100000)⟩, ⟨127, true, (23437/200000)⟩, ⟨149, true, (7129/50000)⟩, ⟨469, true, (651/4000)⟩, ⟨346, true, (93993/1000000)⟩, ⟨234, true, (31251/250000)⟩, ⟨259, true, (321377/1000000)⟩, ⟨247, false, (34387/62500)⟩, ⟨247, true, (84187/250000)⟩, ⟨16, true, (9743/31250)⟩, ⟨249, true, (11399/15625)⟩, ⟨679, true, (64843/500000)⟩, ⟨267, true, (37687/250000)⟩, ⟨579, true, (135377/1000000)⟩, ⟨479, true, (233303/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨345, false, (464233/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (52012196973/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 17, 21, 23, 24, 26, 28, 29, 30, 32, 33, 50, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 79] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [28, 40, 44, 6, 4, 41], ⟨146, true, (71369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [15, 32, 20, 41, 14, 33, 21], ⟨569, true, (69383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [27, 23, 40, 17, 14, 5], ⟨237, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [26, 32, 22, 11, 20, 12, 13], ⟨479, true, (23331/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [27, 33, 23, 12, 17, 34, 2], ⟨579, true, (135381/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [6, 23, 43, 24, 50, 21, 47], ⟨17, true, (125777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [30, 39, 41, 17, 3, 21, 45], ⟨267, true, (3769/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [31, 40, 42, 18, 41, 3, 2], ⟨679, true, (129689/1000000)⟩⟩]
def state52 : List Endpoint := [⟨679, true, (129689/1000000)⟩, ⟨267, true, (3769/25000)⟩, ⟨17, true, (125777/1000000)⟩, ⟨579, true, (135381/1000000)⟩, ⟨479, true, (23331/100000)⟩, ⟨237, true, (137577/1000000)⟩, ⟨569, true, (69383/500000)⟩, ⟨146, true, (71369/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 36, [39, 0], ⟨249, true, (729539/1000000)⟩⟩, ⟨.polynomial 40, [6, 47, 43], ⟨239, true, (323577/1000000)⟩⟩, ⟨.polynomial 41, [50, 3, 41], ⟨247, true, (8419/25000)⟩⟩, ⟨.polynomial 6, [16, 18, 56, 2, 37], ⟨29, true, (1966/15625)⟩⟩, ⟨.polynomial 51, [24, 50, 2, 1, 37], ⟨237, true, (27517/200000)⟩⟩, ⟨.polynomial 63, [15, 22, 54, 45, 38], ⟨145, true, (7913/62500)⟩⟩, ⟨.polynomial 14, [51, 44, 36, 0, 14], ⟨149, true, (71291/500000)⟩⟩, ⟨.polynomial 47, [3, 0, 57, 6, 42], ⟨129, true, (103911/1000000)⟩⟩]
def state53 : List Endpoint := [⟨129, true, (103911/1000000)⟩, ⟨149, true, (71291/500000)⟩, ⟨145, true, (7913/62500)⟩, ⟨237, true, (27517/200000)⟩, ⟨29, true, (1966/15625)⟩, ⟨247, true, (8419/25000)⟩, ⟨239, true, (323577/1000000)⟩, ⟨249, true, (729539/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨129, true, (103911/1000000)⟩, ⟨237, true, (27517/200000)⟩, ⟨249, true, (729539/1000000)⟩, ⟨17, true, (125777/1000000)⟩, ⟨146, true, (71369/500000)⟩, ⟨269, false, (124149/200000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 3, 7, 10, 15, 17, 45, 47, 50, 51, 52, 53, 54, 56, 59] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 16, [4, 12, 6, 2, 7, 0, 5], ⟨147, true, (36563/250000)⟩⟩, ⟨.polynomial 24, [15, 4, 0], ⟨14, true, (365029/1000000)⟩⟩, ⟨.polynomial 26, [3, 14, 10], ⟨239, true, (64717/200000)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (64717/200000)⟩, ⟨14, true, (365029/1000000)⟩, ⟨147, true, (36563/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-365029/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-64717/200000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-729539/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-36563/250000),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (365029/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((365029/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (64717/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((64717/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (729539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((729539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (36563/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((36563/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(255733/500000)), ((31/251),(55291/100000)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((314469/500000),(220/251)), ((74769/250000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305799/1000000),(730243/1000000)), ((707433/1000000),1), ((31/251),(260199/500000)), ((31/251),(99427/250000)), ((98741/125000),1)]

def box0 : Box := [((31/251),(255733/500000)), ((31/251),(55291/100000)), ((535767/1000000),(220/251)), ((8373/15625),(220/251)), ((535767/1000000),(220/251)), ((535767/1000000),(220/251)), ((628603/1000000),(220/251)), ((149179/500000),(2293/3125)), ((43301/200000),(629483/1000000)), ((61157/200000),(730243/1000000)), ((353643/500000),1), ((31/251),(260199/500000)), ((31/251),(99449/250000)), ((98741/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(255733/500000)⟩, ⟨1,1,false,(55291/100000)⟩, ⟨2,12,false,(99449/250000)⟩, ⟨2,13,true,(98741/125000)⟩, ⟨3,10,true,(353643/500000)⟩, ⟨4,3,true,(8373/15625)⟩, ⟨5,9,false,(730243/1000000)⟩, ⟨6,9,true,(61157/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(255733/500000)), ((31/251),(55291/100000)), ((8373/15625),(220/251)), ((267969/500000),(220/251)), ((8373/15625),(220/251)), ((8373/15625),(220/251)), ((628767/1000000),(220/251)), ((59747/200000),(2293/3125)), ((43301/200000),(629483/1000000)), ((61157/200000),(730243/1000000)), ((44211/62500),1), ((31/251),(260199/500000)), ((31/251),(198871/500000)), ((98741/125000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(59747/200000)⟩, ⟨8,6,true,(628767/1000000)⟩, ⟨9,5,true,(8373/15625)⟩, ⟨10,4,true,(8373/15625)⟩, ⟨11,2,true,(8373/15625)⟩, ⟨2,12,false,(198871/500000)⟩, ⟨3,10,true,(44211/62500)⟩, ⟨4,3,true,(267969/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(255733/500000)), ((31/251),(55291/100000)), ((267969/500000),(220/251)), ((267969/500000),(220/251)), ((267969/500000),(220/251)), ((267969/500000),(220/251)), ((78609/125000),(220/251)), ((298943/1000000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305799/1000000),(730243/1000000)), ((707433/1000000),1), ((31/251),(260199/500000)), ((31/251),(99427/250000)), ((98741/125000),1)]
def cutGroup2 : List Cut := [⟨6,9,true,(305799/1000000)⟩, ⟨7,7,true,(298943/1000000)⟩, ⟨8,6,true,(78609/125000)⟩, ⟨9,5,true,(267969/500000)⟩, ⟨10,4,true,(267969/500000)⟩, ⟨11,2,true,(267969/500000)⟩, ⟨2,12,false,(99427/250000)⟩, ⟨3,10,true,(707433/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨4,3,true,(26799/50000)⟩, ⟨7,7,true,(74769/250000)⟩, ⟨8,6,true,(314469/500000)⟩, ⟨9,5,true,(26799/50000)⟩, ⟨10,4,true,(26799/50000)⟩, ⟨11,2,true,(26799/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  exact coordinate_bounds p hbox hs hstate54


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpmm
