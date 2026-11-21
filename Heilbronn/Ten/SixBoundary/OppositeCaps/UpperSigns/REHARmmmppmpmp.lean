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

/-! The scalar contradiction of the RE/HA route Rmmmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmp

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

def facts : List SFact := [Bracket.fact (6,1,8) true, Bracket.fact (8,9,6) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (3,5,7) true, Bracket.fact (6,9,3) true, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb7
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht7 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    exact p.entry_cap_outside (k := 2) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4261788255903/6275000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht18
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb18 = some (Bracket.fact (6,1,8) true))
  let tb19 := (Bracket.fact (6,1,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨489, false, (43867372789/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (54135418019/313750000000)⟩, ⟨35, true, (26747/50000)⟩, ⟨34, true, (215608054259/627500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (48981023/504008000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43867372789/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43867372789/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (4261788255903/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4261788255903/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,3,8) true (26105671/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((26105671/50200000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (54135418019/313750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-54135418019/313750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 3 4 7 9
def clause : Clause := [[(-1,[347, 129]), (-1,[479, 123]), (-1,[379, 124]), (1,[349, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,6,7,9⟩
def clause : Clause := [[(-1,[346, 479]), (1,[347, 469]), (-1,[349, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (1,[357, 249]), (-1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 3) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 29], ⟨679, false, (22583/100000)⟩⟩, ⟨.polynomial 1, [78, 72, 55], ⟨24, true, (283183/1000000)⟩⟩, ⟨.polynomial 2, [11, 56, 33], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [7, 50, 30], ⟨369, false, (1999/3125)⟩⟩, ⟨.polynomial 4, [8, 50, 41], ⟨479, false, (5671/12500)⟩⟩, ⟨.polynomial 5, [84, 60, 83, 64, 21], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [85, 58, 82, 65, 22], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [5, 57, 85, 59, 16], ⟨29, true, (103683/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103683/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨479, false, (5671/12500)⟩, ⟨369, false, (1999/3125)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (283183/1000000)⟩, ⟨679, false, (22583/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 49, 82, 64, 22], ⟨235, true, (112297/1000000)⟩⟩, ⟨.polynomial 9, [65, 53, 2, 54, 11], ⟨234, true, (21911/200000)⟩⟩, ⟨.polynomial 10, [59, 46, 55, 50, 14], ⟨358, true, (1257/10000)⟩⟩, ⟨.polynomial 11, [83, 65, 82, 66, 27], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [83, 64, 81, 66, 28], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [91, 61, 85, 7, 22], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 14, [92, 44, 78, 69, 26], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 15, [1, 45, 79, 63, 27], ⟨139, true, (98979/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨358, true, (1257/10000)⟩, ⟨234, true, (21911/200000)⟩, ⟨235, true, (112297/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 33, 53, 42, 11], ⟨378, true, (7149/62500)⟩⟩, ⟨.polynomial 17, [61, 41, 1, 49, 20], ⟨149, true, (97939/1000000)⟩⟩, ⟨.polynomial 18, [62, 35, 55, 43, 20], ⟨479, true, (66617/500000)⟩⟩, ⟨.polynomial 19, [38, 9, 56, 74, 3, 72, 27], ⟨137, true, (116767/1000000)⟩⟩, ⟨.polynomial 20, [66, 5, 1, 14, 57, 75, 24], ⟨127, true, (2002/15625)⟩⟩, ⟨.polynomial 21, [39, 96, 81, 68, 83, 66, 25], ⟨68, true, (101551/1000000)⟩⟩, ⟨.polynomial 22, [20, 65, 76, 96, 93, 13, 28], ⟨26, true, (186059/1000000)⟩⟩, ⟨.polynomial 23, [77, 65, 52, 14, 76, 66, 29], ⟨267, true, (48423/500000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (48423/500000)⟩, ⟨26, true, (186059/1000000)⟩, ⟨68, true, (101551/1000000)⟩, ⟨127, true, (2002/15625)⟩, ⟨137, true, (116767/1000000)⟩, ⟨479, true, (66617/500000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨378, true, (7149/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [12, 61, 45, 68, 53, 8, 20], ⟨147, true, (134353/1000000)⟩⟩, ⟨.polynomial 25, [16, 0, 76, 73, 82, 60, 34], ⟨357, true, (51977/500000)⟩⟩, ⟨.polynomial 26, [83, 8, 63, 81, 19, 1, 31], ⟨279, true, (100287/1000000)⟩⟩, ⟨.polynomial 27, [18, 14, 70, 79, 85, 59, 31], ⟨256, true, (106479/1000000)⟩⟩, ⟨.polynomial 28, [81, 48, 1, 16, 80, 49, 25], ⟨479, true, (9381/62500)⟩⟩, ⟨.polynomial 29, [53, 92, 93, 52, 96, 50, 28], ⟨15, true, (7181/62500)⟩⟩, ⟨.polynomial 30, [12, 6, 15, 59, 82, 51, 39], ⟨679, true, (94771/1000000)⟩⟩, ⟨.polynomial 31, [79, 49, 13, 69, 15, 59, 35], ⟨168, true, (25087/250000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (25087/250000)⟩, ⟨679, true, (94771/1000000)⟩, ⟨15, true, (7181/62500)⟩, ⟨479, true, (9381/62500)⟩, ⟨256, true, (106479/1000000)⟩, ⟨279, true, (100287/1000000)⟩, ⟨357, true, (51977/500000)⟩, ⟨147, true, (134353/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨168, true, (25087/250000)⟩, ⟨679, true, (94771/1000000)⟩, ⟨15, true, (7181/62500)⟩, ⟨479, true, (9381/62500)⟩, ⟨256, true, (106479/1000000)⟩, ⟨357, true, (51977/500000)⟩, ⟨147, true, (134353/1000000)⟩, ⟨267, true, (48423/500000)⟩, ⟨26, true, (186059/1000000)⟩, ⟨68, true, (101551/1000000)⟩, ⟨127, true, (2002/15625)⟩, ⟨137, true, (116767/1000000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨378, true, (7149/62500)⟩, ⟨129, true, (243/2500)⟩, ⟨358, true, (1257/10000)⟩, ⟨234, true, (21911/200000)⟩, ⟨235, true, (112297/1000000)⟩, ⟨29, true, (103683/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411891945741/627500000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (54135418019/313750000000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 23, 24, 25, 26, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 58, 60, 61, 64, 65, 66, 67, 69, 71, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 93, 95, 96, 97, 98, 100, 102, 103, 105, 106, 110, 111] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [16, 39, 62, 50, 20, 3, 25], ⟨279, true, (4137/40000)⟩⟩, ⟨.polynomial 33, [9, 72, 62], ⟨24, true, (372059/1000000)⟩⟩, ⟨.polynomial 34, [72, 69, 8], ⟨14, true, (320353/1000000)⟩⟩, ⟨.polynomial 35, [73, 67, 6], ⟨49, true, (10503/31250)⟩⟩, ⟨.polynomial 36, [65, 8, 52], ⟨245, true, (292479/1000000)⟩⟩, ⟨.polynomial 37, [66, 12, 50], ⟨247, true, (141423/500000)⟩⟩, ⟨.polynomial 38, [65, 5, 47], ⟨259, true, (11577/40000)⟩⟩, ⟨.polynomial 39, [33, 60, 53], ⟨359, true, (16097/50000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (16097/50000)⟩, ⟨259, true, (11577/40000)⟩, ⟨247, true, (141423/500000)⟩, ⟨245, true, (292479/1000000)⟩, ⟨49, true, (10503/31250)⟩, ⟨14, true, (320353/1000000)⟩, ⟨24, true, (372059/1000000)⟩, ⟨279, true, (4137/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [32, 58, 11], ⟨347, false, (72823/125000)⟩⟩, ⟨.polynomial 41, [20, 60, 49], ⟨136, true, (302767/1000000)⟩⟩, ⟨.polynomial 42, [61, 60, 11], ⟨369, true, (280771/1000000)⟩⟩, ⟨.polynomial 43, [24, 61, 48], ⟨389, true, (9387/31250)⟩⟩, ⟨.polynomial 44, [28], ⟨123, true, (21911/200000)⟩⟩, ⟨.polynomial 45, [15], ⟨13, true, (7181/62500)⟩⟩, ⟨.polynomial 46, [72], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [51, 76, 86, 23, 50, 47], ⟨16, false, (24337/40000)⟩⟩]
def state5 : List Endpoint := [⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (7181/62500)⟩, ⟨123, true, (21911/200000)⟩, ⟨389, true, (9387/31250)⟩, ⟨369, true, (280771/1000000)⟩, ⟨136, true, (302767/1000000)⟩, ⟨347, false, (72823/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [52, 77, 87, 24, 90, 45], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [53, 78, 88, 25, 3, 4, 42], ⟨136, false, (60997/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [54, 79, 89, 26, 90, 37, 42], ⟨369, false, (565553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [55, 80, 90, 27, 16, 81], ⟨146, true, (136717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [56, 81, 91, 28, 16, 80], ⟨469, true, (138839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 68, 90, 91, 96, 37, 38], ⟨237, true, (98079/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [55, 69, 91, 92, 58, 52], ⟨247, false, (14687/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 70, 92, 93, 89, 35, 65], ⟨179, true, (93699/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (93699/1000000)⟩, ⟨247, false, (14687/25000)⟩, ⟨237, true, (98079/1000000)⟩, ⟨469, true, (138839/1000000)⟩, ⟨146, true, (136717/1000000)⟩, ⟨369, false, (565553/1000000)⟩, ⟨136, false, (60997/100000)⟩, ⟨126, false, (627687/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [55, 68, 33, 95, 99, 40, 87], ⟨236, true, (1488/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 31, 35, 19, 18, 71, 67], ⟨579, true, (30777/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [3, 71, 33, 87, 19, 72, 0], ⟨569, true, (6443/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 30, 26, 21, 90, 81, 15], ⟨378, true, (159923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [55, 2, 27, 87, 3, 80, 17], ⟨367, true, (29139/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,5, false⟩, [12, 69, 36, 39, 24, 78, 77], ⟨457, true, (63631/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [13, 70, 37, 40, 90, 42, 9], ⟨479, true, (194601/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [14, 71, 38, 41, 24, 73, 4], ⟨579, true, (64711/500000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (64711/500000)⟩, ⟨479, true, (194601/1000000)⟩, ⟨457, true, (63631/500000)⟩, ⟨367, true, (29139/250000)⟩, ⟨378, true, (159923/1000000)⟩, ⟨569, true, (6443/50000)⟩, ⟨579, true, (30777/250000)⟩, ⟨236, true, (1488/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨579, true, (64711/500000)⟩, ⟨479, true, (194601/1000000)⟩, ⟨457, true, (63631/500000)⟩, ⟨367, true, (29139/250000)⟩, ⟨378, true, (159923/1000000)⟩, ⟨179, true, (93699/1000000)⟩, ⟨237, true, (98079/1000000)⟩, ⟨146, true, (136717/1000000)⟩, ⟨369, false, (565553/1000000)⟩, ⟨136, false, (60997/100000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨13, true, (7181/62500)⟩, ⟨123, true, (21911/200000)⟩, ⟨136, true, (302767/1000000)⟩, ⟨347, false, (72823/125000)⟩, ⟨359, true, (16097/50000)⟩, ⟨247, true, (141423/500000)⟩, ⟨24, true, (372059/1000000)⟩, ⟨168, true, (25087/250000)⟩, ⟨679, true, (94771/1000000)⟩, ⟨357, true, (51977/500000)⟩, ⟨147, true, (134353/1000000)⟩, ⟨137, true, (116767/1000000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨358, true, (1257/10000)⟩, ⟨234, true, (21911/200000)⟩, ⟨29, true, (103683/1000000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (54135418019/313750000000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 30, 32, 33, 37, 38, 43, 44, 46, 47, 48, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 65, 66, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [35, 51, 54, 58, 6, 18, 61], ⟨267, true, (131979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [35, 8, 16, 59, 75, 20, 74], ⟨26, true, (37879/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [18, 51, 5, 60, 57, 3], ⟨469, true, (2837/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [19, 52, 6, 61, 20, 53, 3], ⟨569, true, (423/3125)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [37, 5, 57, 61, 32, 41], ⟨247, false, (545373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [38, 6, 58, 62, 19, 68, 31], ⟨127, true, (41833/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [15, 51, 9, 30, 61, 31, 3], ⟨479, true, (24653/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [16, 52, 10, 31, 24, 53, 3], ⟨579, true, (68007/500000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (68007/500000)⟩, ⟨479, true, (24653/125000)⟩, ⟨127, true, (41833/250000)⟩, ⟨247, false, (545373/1000000)⟩, ⟨569, true, (423/3125)⟩, ⟨469, true, (2837/20000)⟩, ⟨26, true, (37879/200000)⟩, ⟨267, true, (131979/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [16, 29, 61, 11, 21, 75, 74], ⟨17, true, (25451/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [40, 29, 57, 16, 37, 23, 73], ⟨236, true, (389/4000)⟩⟩, ⟨.polynomial 47, [59, 31], ⟨249, true, (694621/1000000)⟩⟩, ⟨.polynomial 0, [60, 32], ⟨349, true, (694621/1000000)⟩⟩, ⟨.polynomial 1, [10, 82, 74], ⟨24, true, (75079/200000)⟩⟩, ⟨.polynomial 48, [82, 81, 15], ⟨45, true, (156631/500000)⟩⟩, ⟨.polynomial 49, [83, 5, 37], ⟨14, true, (22163/62500)⟩⟩, ⟨.polynomial 50, [6, 80, 60], ⟨16, true, (62651/200000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (62651/200000)⟩, ⟨14, true, (22163/62500)⟩, ⟨45, true, (156631/500000)⟩, ⟨24, true, (75079/200000)⟩, ⟨349, true, (694621/1000000)⟩, ⟨249, true, (694621/1000000)⟩, ⟨236, true, (389/4000)⟩, ⟨17, true, (25451/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [78, 15, 65], ⟨247, true, (317979/1000000)⟩⟩, ⟨.polynomial 52, [75, 20, 66], ⟨347, true, (75639/250000)⟩⟩, ⟨.polynomial 4, [51, 71, 11], ⟨347, false, (16733/31250)⟩⟩, ⟨.polynomial 53, [41, 72, 11], ⟨359, true, (41621/125000)⟩⟩, ⟨.polynomial 54, [24, 73, 63], ⟨389, true, (345923/1000000)⟩⟩, ⟨.polynomial 6, [95, 10, 50, 49, 63], ⟨239, true, (22017/200000)⟩⟩, ⟨.polynomial 7, [9, 48, 95, 11, 60], ⟨29, true, (28833/250000)⟩⟩, ⟨.polynomial 8, [97, 50, 95, 87, 64], ⟨235, true, (23629/200000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (23629/200000)⟩, ⟨29, true, (28833/250000)⟩, ⟨239, true, (22017/200000)⟩, ⟨389, true, (345923/1000000)⟩, ⟨359, true, (41621/125000)⟩, ⟨347, false, (16733/31250)⟩, ⟨347, true, (75639/250000)⟩, ⟨247, true, (317979/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 9, [88, 12, 2, 80, 56], ⟨234, true, (110189/1000000)⟩⟩, ⟨.polynomial 10, [85, 4, 81, 5, 58], ⟨358, true, (19299/125000)⟩⟩, ⟨.polynomial 55, [85, 75, 84, 49, 7], ⟨146, true, (143871/1000000)⟩⟩, ⟨.polynomial 56, [85, 20, 15, 76, 8], ⟨469, true, (77449/500000)⟩⟩, ⟨.polynomial 13, [101, 87, 13, 42, 66], ⟨13, true, (117959/1000000)⟩⟩, ⟨.polynomial 14, [102, 54, 95, 92, 68], ⟨129, true, (9781/100000)⟩⟩, ⟨.polynomial 15, [1, 55, 96, 89, 69], ⟨139, true, (101057/1000000)⟩⟩, ⟨.polynomial 57, [90, 77, 0, 83, 43], ⟨149, true, (26707/250000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (26707/250000)⟩, ⟨139, true, (101057/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨13, true, (117959/1000000)⟩, ⟨469, true, (77449/500000)⟩, ⟨146, true, (143871/1000000)⟩, ⟨358, true, (19299/125000)⟩, ⟨234, true, (110189/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨149, true, (26707/250000)⟩, ⟨139, true, (101057/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨469, true, (77449/500000)⟩, ⟨146, true, (143871/1000000)⟩, ⟨358, true, (19299/125000)⟩, ⟨234, true, (110189/1000000)⟩, ⟨235, true, (23629/200000)⟩, ⟨29, true, (28833/250000)⟩, ⟨239, true, (22017/200000)⟩, ⟨389, true, (345923/1000000)⟩, ⟨347, false, (16733/31250)⟩, ⟨347, true, (75639/250000)⟩, ⟨247, true, (317979/1000000)⟩, ⟨16, true, (62651/200000)⟩, ⟨45, true, (156631/500000)⟩, ⟨24, true, (75079/200000)⟩, ⟨349, true, (694621/1000000)⟩, ⟨249, true, (694621/1000000)⟩, ⟨236, true, (389/4000)⟩, ⟨17, true, (25451/200000)⟩, ⟨579, true, (68007/500000)⟩, ⟨479, true, (24653/125000)⟩, ⟨127, true, (41833/250000)⟩, ⟨247, false, (545373/1000000)⟩, ⟨267, true, (131979/1000000)⟩, ⟨457, true, (63631/500000)⟩, ⟨367, true, (29139/250000)⟩, ⟨179, true, (93699/1000000)⟩, ⟨237, true, (98079/1000000)⟩, ⟨369, false, (565553/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨123, true, (21911/200000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (54135418019/313750000000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 35, 37, 38, 40, 42, 43, 44, 46, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [28, 6, 57, 63, 1, 13, 41], ⟨137, true, (122077/1000000)⟩⟩, ⟨.polynomial 22, [17, 59, 63, 72, 70, 8, 40], ⟨26, true, (205669/1000000)⟩⟩, ⟨.polynomial 24, [6, 59, 51, 19, 55, 3, 32], ⟨147, true, (309/2000)⟩⟩, ⟨.polynomial 58, [10, 25, 64, 20, 32, 57, 44], ⟨357, true, (110693/1000000)⟩⟩, ⟨.polynomial 30, [4, 29, 6, 57, 22, 53, 46], ⟨679, true, (50083/500000)⟩⟩, ⟨.polynomial 32, [11, 33, 68, 62, 39, 27, 43], ⟨279, true, (110067/1000000)⟩⟩, ⟨.polynomial 33, [4, 75, 68], ⟨24, true, (391669/1000000)⟩⟩, ⟨.polynomial 34, [75, 27, 4], ⟨14, true, (74951/200000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (74951/200000)⟩, ⟨24, true, (391669/1000000)⟩, ⟨279, true, (110067/1000000)⟩, ⟨679, true, (50083/500000)⟩, ⟨357, true, (110693/1000000)⟩, ⟨147, true, (309/2000)⟩, ⟨26, true, (205669/1000000)⟩, ⟨137, true, (122077/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [69, 2, 29], ⟨259, true, (339081/1000000)⟩⟩, ⟨.polynomial 59, [34, 3, 4], ⟨269, true, (85553/250000)⟩⟩, ⟨.polynomial 42, [37, 67, 5], ⟨369, true, (154861/500000)⟩⟩, ⟨.polynomial 60, [3, 55], ⟨15, true, (26859/200000)⟩⟩, ⟨.polynomial 44, [18], ⟨123, true, (110189/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (26859/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [60, 76, 83, 12, 0, 1, 52], ⟨136, false, (60727/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [61, 77, 84, 13, 85, 24, 52], ⟨369, false, (141253/250000)⟩⟩]
def state13 : List Endpoint := [⟨369, false, (141253/250000)⟩, ⟨136, false, (60727/100000)⟩, ⟨13, true, (26859/200000)⟩, ⟨123, true, (110189/1000000)⟩, ⟨15, true, (26859/200000)⟩, ⟨369, true, (154861/500000)⟩, ⟨269, true, (85553/250000)⟩, ⟨259, true, (339081/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [60, 42, 83, 84, 89, 22, 23], ⟨237, true, (98997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 43, 84, 85, 83, 17, 67], ⟨179, true, (94959/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [50, 67, 83, 38, 33, 74, 73], ⟨457, true, (13133/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 16, 42, 32, 10, 73, 69], ⟨579, true, (17047/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [44, 73, 45, 82, 11, 74, 0], ⟨569, true, (142359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [62, 24, 11, 83, 27, 38], ⟨346, true, (3727/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 44, 16, 35, 86, 81, 32], ⟨378, true, (46189/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [63, 3, 17, 84, 42, 81, 12], ⟨367, true, (15067/125000)⟩⟩]
def state14 : List Endpoint := [⟨367, true, (15067/125000)⟩, ⟨378, true, (46189/250000)⟩, ⟨346, true, (3727/40000)⟩, ⟨569, true, (142359/1000000)⟩, ⟨579, true, (17047/125000)⟩, ⟨457, true, (13133/100000)⟩, ⟨179, true, (94959/1000000)⟩, ⟨237, true, (98997/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [55, 73, 49, 47, 42, 24, 27], ⟨479, true, (206731/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [56, 74, 50, 48, 16, 75, 4], ⟨579, true, (71309/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 81, 84, 4, 9, 39, 87], ⟨267, true, (139189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [38, 80, 3, 5, 44, 2], ⟨469, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [65, 0, 17, 6, 101, 21, 36], ⟨26, true, (103777/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,4, true⟩, [66, 4, 86, 41, 35, 70], ⟨247, false, (66341/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 5, 87, 42, 17, 93, 32], ⟨127, true, (8403/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [16, 80, 7, 30, 48, 31, 3], ⟨479, true, (103427/500000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (103427/500000)⟩, ⟨127, true, (8403/50000)⟩, ⟨247, false, (66341/125000)⟩, ⟨26, true, (103777/500000)⟩, ⟨469, true, (156617/1000000)⟩, ⟨267, true, (139189/1000000)⟩, ⟨579, true, (71309/500000)⟩, ⟨479, true, (206731/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨479, true, (103427/500000)⟩, ⟨127, true, (8403/50000)⟩, ⟨247, false, (66341/125000)⟩, ⟨26, true, (103777/500000)⟩, ⟨469, true, (156617/1000000)⟩, ⟨267, true, (139189/1000000)⟩, ⟨579, true, (71309/500000)⟩, ⟨367, true, (15067/125000)⟩, ⟨378, true, (46189/250000)⟩, ⟨346, true, (3727/40000)⟩, ⟨457, true, (13133/100000)⟩, ⟨179, true, (94959/1000000)⟩, ⟨237, true, (98997/1000000)⟩, ⟨369, false, (141253/250000)⟩, ⟨13, true, (26859/200000)⟩, ⟨123, true, (110189/1000000)⟩, ⟨679, true, (50083/500000)⟩, ⟨357, true, (110693/1000000)⟩, ⟨147, true, (309/2000)⟩, ⟨149, true, (26707/250000)⟩, ⟨129, true, (9781/100000)⟩, ⟨358, true, (19299/125000)⟩, ⟨234, true, (110189/1000000)⟩, ⟨29, true, (28833/250000)⟩, ⟨239, true, (22017/200000)⟩, ⟨16, true, (62651/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (54135418019/313750000000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 18, 19, 27, 28, 29, 32, 34, 37, 38, 40, 41, 46, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [13, 16, 51, 7, 14, 25, 60], ⟨17, true, (68287/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [30, 43, 5, 47, 23, 59, 25], ⟨236, true, (97577/1000000)⟩⟩, ⟨.polynomial 47, [49, 18], ⟨249, true, (43751/62500)⟩⟩, ⟨.polynomial 0, [50, 19], ⟨349, true, (43751/62500)⟩⟩, ⟨.polynomial 1, [7, 67, 60], ⟨24, true, (196777/500000)⟩⟩, ⟨.polynomial 48, [67, 66, 15], ⟨45, true, (31733/100000)⟩⟩, ⟨.polynomial 50, [5, 65, 49], ⟨16, true, (161287/500000)⟩⟩, ⟨.polynomial 51, [63, 12, 54], ⟨247, true, (325189/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (325189/1000000)⟩, ⟨16, true, (161287/500000)⟩, ⟨45, true, (31733/100000)⟩, ⟨24, true, (196777/500000)⟩, ⟨349, true, (43751/62500)⟩, ⟨249, true, (43751/62500)⟩, ⟨236, true, (97577/1000000)⟩, ⟨17, true, (68287/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [17, 60, 57], ⟨345, true, (11167/40000)⟩⟩, ⟨.polynomial 4, [40, 60, 9], ⟨347, false, (262913/500000)⟩⟩, ⟨.polynomial 53, [27, 61, 16], ⟨359, true, (346311/1000000)⟩⟩, ⟨.polynomial 54, [19, 62, 52], ⟨389, true, (92689/250000)⟩⟩, ⟨.polynomial 6, [79, 9, 35, 34, 52], ⟨239, true, (112767/1000000)⟩⟩, ⟨.polynomial 7, [8, 33, 79, 10, 49], ⟨29, true, (7387/62500)⟩⟩, ⟨.polynomial 8, [81, 35, 79, 72, 53], ⟨235, true, (30819/250000)⟩⟩, ⟨.polynomial 9, [73, 11, 2, 68, 45], ⟨234, true, (22259/200000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (22259/200000)⟩, ⟨235, true, (30819/250000)⟩, ⟨29, true, (7387/62500)⟩, ⟨239, true, (112767/1000000)⟩, ⟨389, true, (92689/250000)⟩, ⟨359, true, (346311/1000000)⟩, ⟨347, false, (262913/500000)⟩, ⟨345, true, (11167/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 10, [7, 4, 69, 5, 47], ⟨358, true, (41091/250000)⟩⟩, ⟨.polynomial 62, [1, 21, 73, 13, 52], ⟨346, true, (94161/1000000)⟩⟩, ⟨.polynomial 55, [72, 65, 0, 36, 8], ⟨146, true, (15041/100000)⟩⟩, ⟨.polynomial 56, [1, 19, 15, 66, 9], ⟨469, true, (160849/1000000)⟩⟩, ⟨.polynomial 14, [86, 39, 80, 77, 57], ⟨129, true, (24727/250000)⟩⟩, ⟨.polynomial 15, [35, 40, 81, 75, 58], ⟨139, true, (104767/1000000)⟩⟩, ⟨.polynomial 57, [76, 66, 0, 72, 50], ⟨149, true, (107463/1000000)⟩⟩, ⟨.polynomial 22, [18, 75, 79, 88, 86, 8, 56], ⟨26, true, (105163/500000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (105163/500000)⟩, ⟨149, true, (107463/1000000)⟩, ⟨139, true, (104767/1000000)⟩, ⟨129, true, (24727/250000)⟩, ⟨469, true, (160849/1000000)⟩, ⟨146, true, (15041/100000)⟩, ⟨346, true, (94161/1000000)⟩, ⟨358, true, (41091/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [5, 75, 67, 20, 71, 2, 37], ⟨147, true, (157223/1000000)⟩⟩, ⟨.polynomial 58, [10, 25, 80, 21, 37, 73, 60], ⟨357, true, (7117/62500)⟩⟩, ⟨.polynomial 30, [3, 31, 5, 73, 23, 69, 62], ⟨679, true, (50917/500000)⟩⟩, ⟨.polynomial 32, [11, 38, 84, 78, 42, 27, 59], ⟨279, true, (55849/500000)⟩⟩, ⟨.polynomial 33, [4, 91, 84], ⟨24, true, (198163/500000)⟩⟩, ⟨.polynomial 34, [91, 28, 4], ⟨14, true, (386797/1000000)⟩⟩, ⟨.polynomial 38, [85, 2, 36], ⟨259, true, (86829/250000)⟩⟩, ⟨.polynomial 59, [36, 3, 4], ⟨269, true, (352721/1000000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (352721/1000000)⟩, ⟨259, true, (86829/250000)⟩, ⟨14, true, (386797/1000000)⟩, ⟨24, true, (198163/500000)⟩, ⟨279, true, (55849/500000)⟩, ⟨679, true, (50917/500000)⟩, ⟨357, true, (7117/62500)⟩, ⟨147, true, (157223/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [14, 84, 81], ⟨345, true, (280161/1000000)⟩⟩, ⟨.polynomial 64, [15, 40, 80], ⟨347, true, (307697/1000000)⟩⟩, ⟨.polynomial 65, [8, 85, 40], ⟨359, true, (34949/100000)⟩⟩, ⟨.polynomial 42, [42, 86, 8], ⟨369, true, (31537/100000)⟩⟩, ⟨.polynomial 60, [6, 74], ⟨15, true, (138611/1000000)⟩⟩, ⟨.polynomial 44, [21], ⟨123, true, (22259/200000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (138611/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨135, false, (719839/1000000)⟩⟩]
def state20 : List Endpoint := [⟨135, false, (719839/1000000)⟩, ⟨13, true, (138611/1000000)⟩, ⟨123, true, (22259/200000)⟩, ⟨15, true, (138611/1000000)⟩, ⟨369, true, (31537/100000)⟩, ⟨359, true, (34949/100000)⟩, ⟨347, true, (307697/1000000)⟩, ⟨345, true, (280161/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [80, 96, 103, 16, 104, 27, 71], ⟨369, false, (564651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [79, 51, 102, 103, 108, 25, 26], ⟨237, true, (99881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [80, 52, 103, 104, 102, 19, 86], ⟨179, true, (95049/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [70, 86, 102, 42, 37, 93, 92], ⟨457, true, (8247/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [46, 91, 49, 100, 13, 92, 50], ⟨569, true, (73129/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [80, 25, 13, 101, 29, 41], ⟨346, true, (94699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 46, 18, 38, 104, 99, 34], ⟨378, true, (3921/20000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [81, 53, 19, 102, 45, 99, 11], ⟨367, true, (121331/1000000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (121331/1000000)⟩, ⟨378, true, (3921/20000)⟩, ⟨346, true, (94699/1000000)⟩, ⟨569, true, (73129/500000)⟩, ⟨457, true, (8247/62500)⟩, ⟨179, true, (95049/1000000)⟩, ⟨237, true, (99881/1000000)⟩, ⟨369, false, (564651/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨367, true, (121331/1000000)⟩, ⟨378, true, (3921/20000)⟩, ⟨346, true, (94699/1000000)⟩, ⟨569, true, (73129/500000)⟩, ⟨457, true, (8247/62500)⟩, ⟨179, true, (95049/1000000)⟩, ⟨237, true, (99881/1000000)⟩, ⟨369, false, (564651/1000000)⟩, ⟨135, false, (719839/1000000)⟩, ⟨13, true, (138611/1000000)⟩, ⟨123, true, (22259/200000)⟩, ⟨369, true, (31537/100000)⟩, ⟨359, true, (34949/100000)⟩, ⟨347, true, (307697/1000000)⟩, ⟨259, true, (86829/250000)⟩, ⟨24, true, (198163/500000)⟩, ⟨679, true, (50917/500000)⟩, ⟨357, true, (7117/62500)⟩, ⟨147, true, (157223/1000000)⟩, ⟨149, true, (107463/1000000)⟩, ⟨129, true, (24727/250000)⟩, ⟨469, true, (160849/1000000)⟩, ⟨358, true, (41091/250000)⟩, ⟨234, true, (22259/200000)⟩, ⟨29, true, (7387/62500)⟩, ⟨239, true, (112767/1000000)⟩, ⟨347, false, (262913/500000)⟩, ⟨247, true, (325189/1000000)⟩, ⟨16, true, (161287/500000)⟩, ⟨349, true, (43751/62500)⟩, ⟨249, true, (43751/62500)⟩, ⟨127, true, (8403/50000)⟩, ⟨267, true, (139189/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 19, 21, 22, 23, 25, 27, 28, 31, 32, 34, 35, 38, 40, 41, 44, 45, 49, 53, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [33, 49, 32, 31, 30, 19, 21], ⟨479, true, (209551/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 50, 33, 32, 15, 51, 4], ⟨579, true, (144939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 57, 60, 4, 8, 29, 63], ⟨267, true, (140807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [29, 56, 3, 5, 32, 2], ⟨469, true, (161547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [30, 57, 4, 6, 16, 58, 2], ⟨569, true, (147717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [42, 1, 16, 7, 77, 20, 29], ⟨26, true, (42349/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 5, 63, 19, 16, 69, 26], ⟨127, true, (169079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [44, 6, 64, 20, 44], ⟨347, false, (523129/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, false, (523129/1000000)⟩, ⟨127, true, (169079/1000000)⟩, ⟨26, true, (42349/200000)⟩, ⟨569, true, (147717/1000000)⟩, ⟨469, true, (161547/1000000)⟩, ⟨267, true, (140807/1000000)⟩, ⟨579, true, (144939/1000000)⟩, ⟨479, true, (209551/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [15, 24, 65, 8, 17, 36, 74], ⟨17, true, (139037/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [44, 57, 5, 61, 32, 73, 34], ⟨236, true, (98083/1000000)⟩⟩, ⟨.polynomial 47, [63, 26], ⟨249, true, (175421/250000)⟩⟩, ⟨.polynomial 0, [64, 27], ⟨349, true, (175421/250000)⟩⟩, ⟨.polynomial 1, [6, 81, 74], ⟨24, true, (79549/200000)⟩⟩, ⟨.polynomial 48, [81, 80, 17], ⟨45, true, (4968/15625)⟩⟩, ⟨.polynomial 50, [5, 79, 63], ⟨16, true, (325037/1000000)⟩⟩, ⟨.polynomial 51, [77, 12, 68], ⟨247, true, (326807/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (326807/1000000)⟩, ⟨16, true, (325037/1000000)⟩, ⟨45, true, (4968/15625)⟩, ⟨24, true, (79549/200000)⟩, ⟨349, true, (175421/250000)⟩, ⟨249, true, (175421/250000)⟩, ⟨236, true, (98083/1000000)⟩, ⟨17, true, (139037/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 61, [18, 74, 71], ⟨345, true, (280699/1000000)⟩⟩, ⟨.polynomial 53, [34, 74, 15], ⟨359, true, (351811/1000000)⟩⟩, ⟨.polynomial 54, [19, 75, 65], ⟨389, true, (7641/20000)⟩⟩, ⟨.polynomial 6, [91, 8, 43, 42, 65], ⟨239, true, (56819/500000)⟩⟩, ⟨.polynomial 7, [7, 40, 91, 9, 62], ⟨29, true, (23867/200000)⟩⟩, ⟨.polynomial 8, [93, 43, 91, 85, 66], ⟨235, true, (125059/1000000)⟩⟩, ⟨.polynomial 9, [86, 10, 2, 81, 58], ⟨234, true, (111643/1000000)⟩⟩, ⟨.polynomial 10, [6, 4, 82, 5, 60], ⟨358, true, (42377/250000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (42377/250000)⟩, ⟨234, true, (111643/1000000)⟩, ⟨235, true, (125059/1000000)⟩, ⟨29, true, (23867/200000)⟩, ⟨239, true, (56819/500000)⟩, ⟨389, true, (7641/20000)⟩, ⟨359, true, (351811/1000000)⟩, ⟨345, true, (280699/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [1, 20, 86, 12, 65], ⟨346, true, (23757/250000)⟩⟩, ⟨.polynomial 55, [85, 78, 0, 43, 17], ⟨146, true, (2374/15625)⟩⟩, ⟨.polynomial 56, [1, 25, 14, 79, 18], ⟨469, true, (20351/125000)⟩⟩, ⟨.polynomial 14, [98, 46, 93, 90, 70], ⟨129, true, (98987/1000000)⟩⟩, ⟨.polynomial 15, [37, 47, 94, 88, 71], ⟨139, true, (13187/125000)⟩⟩, ⟨.polynomial 57, [89, 79, 0, 85, 37], ⟨149, true, (53881/500000)⟩⟩, ⟨.polynomial 24, [4, 87, 79, 18, 83, 1, 37], ⟨147, true, (157969/1000000)⟩⟩, ⟨.polynomial 58, [9, 30, 92, 19, 37, 85, 72], ⟨357, true, (28737/250000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (28737/250000)⟩, ⟨147, true, (157969/1000000)⟩, ⟨149, true, (53881/500000)⟩, ⟨139, true, (13187/125000)⟩, ⟨129, true, (98987/1000000)⟩, ⟨469, true, (20351/125000)⟩, ⟨146, true, (2374/15625)⟩, ⟨346, true, (23757/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨357, true, (28737/250000)⟩, ⟨147, true, (157969/1000000)⟩, ⟨149, true, (53881/500000)⟩, ⟨129, true, (98987/1000000)⟩, ⟨469, true, (20351/125000)⟩, ⟨346, true, (23757/250000)⟩, ⟨358, true, (42377/250000)⟩, ⟨234, true, (111643/1000000)⟩, ⟨235, true, (125059/1000000)⟩, ⟨29, true, (23867/200000)⟩, ⟨239, true, (56819/500000)⟩, ⟨389, true, (7641/20000)⟩, ⟨247, true, (326807/1000000)⟩, ⟨16, true, (325037/1000000)⟩, ⟨45, true, (4968/15625)⟩, ⟨24, true, (79549/200000)⟩, ⟨349, true, (175421/250000)⟩, ⟨249, true, (175421/250000)⟩, ⟨236, true, (98083/1000000)⟩, ⟨17, true, (139037/1000000)⟩, ⟨347, false, (523129/1000000)⟩, ⟨127, true, (169079/1000000)⟩, ⟨569, true, (147717/1000000)⟩, ⟨267, true, (140807/1000000)⟩, ⟨579, true, (144939/1000000)⟩, ⟨479, true, (209551/1000000)⟩, ⟨367, true, (121331/1000000)⟩, ⟨457, true, (8247/62500)⟩, ⟨179, true, (95049/1000000)⟩, ⟨123, true, (22259/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 36, 37, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [2, 23, 3, 50, 17, 46, 39], ⟨679, true, (51133/500000)⟩⟩, ⟨.polynomial 32, [8, 29, 61, 55, 30, 26, 36], ⟨279, true, (112351/1000000)⟩⟩, ⟨.polynomial 34, [67, 21, 3], ⟨14, true, (195003/500000)⟩⟩, ⟨.polynomial 38, [61, 1, 27], ⟨259, true, (35029/100000)⟩⟩, ⟨.polynomial 59, [27, 2, 3], ⟨269, true, (11107/31250)⟩⟩, ⟨.polynomial 63, [10, 60, 57], ⟨345, true, (70257/250000)⟩⟩, ⟨.polynomial 64, [11, 32, 56], ⟨347, true, (309359/1000000)⟩⟩, ⟨.polynomial 65, [7, 61, 31], ⟨359, true, (352887/1000000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (352887/1000000)⟩, ⟨347, true, (309359/1000000)⟩, ⟨345, true, (70257/250000)⟩, ⟨269, true, (11107/31250)⟩, ⟨259, true, (35029/100000)⟩, ⟨14, true, (195003/500000)⟩, ⟨279, true, (112351/1000000)⟩, ⟨679, true, (51133/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [34, 62, 7], ⟨369, true, (316597/1000000)⟩⟩, ⟨.polynomial 60, [6, 50], ⟨15, true, (139761/1000000)⟩⟩, ⟨.polynomial 44, [17], ⟨123, true, (111643/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (139761/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨135, false, (179743/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 40, 77, 78, 82, 20, 21], ⟨237, true, (100183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 41, 78, 79, 77, 16, 61], ⟨179, true, (95091/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [46, 61, 77, 34, 29, 68, 67], ⟨457, true, (132047/1000000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (132047/1000000)⟩, ⟨179, true, (95091/1000000)⟩, ⟨237, true, (100183/1000000)⟩, ⟨135, false, (179743/250000)⟩, ⟨13, true, (139761/1000000)⟩, ⟨123, true, (111643/1000000)⟩, ⟨15, true, (139761/1000000)⟩, ⟨369, true, (316597/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 20, 11, 75, 23, 32], ⟨346, true, (95189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [55, 21, 12, 76, 27, 51], ⟨369, false, (281797/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 43, 16, 30, 79, 74, 29], ⟨378, true, (100387/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [56, 43, 17, 77, 37, 74, 10], ⟨367, true, (60797/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [50, 66, 43, 41, 37, 22, 24], ⟨479, true, (105293/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 67, 44, 42, 17, 68, 43], ⟨579, true, (145859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 74, 77, 5, 8, 34, 80], ⟨267, true, (141191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [43, 73, 3, 6, 39, 2], ⟨469, true, (163061/1000000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (163061/1000000)⟩, ⟨267, true, (141191/1000000)⟩, ⟨579, true, (145859/1000000)⟩, ⟨479, true, (105293/500000)⟩, ⟨367, true, (60797/500000)⟩, ⟨378, true, (100387/500000)⟩, ⟨369, false, (281797/500000)⟩, ⟨346, true, (95189/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [44, 74, 4, 7, 16, 75, 2], ⟨569, true, (7441/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [59, 1, 16, 8, 94, 40, 34], ⟨26, true, (106443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 5, 80, 19, 15, 86, 29], ⟨127, true, (169233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [61, 6, 81, 20, 61], ⟨347, false, (261047/500000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [10, 27, 82, 8, 16, 41, 91], ⟨17, true, (139773/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [61, 74, 5, 78, 36, 90, 39], ⟨236, true, (49123/500000)⟩⟩, ⟨.polynomial 47, [80, 29], ⟨249, true, (175529/250000)⟩⟩, ⟨.polynomial 0, [81, 30], ⟨349, true, (175529/250000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (175529/250000)⟩, ⟨249, true, (175529/250000)⟩, ⟨236, true, (49123/500000)⟩, ⟨17, true, (139773/1000000)⟩, ⟨347, false, (261047/500000)⟩, ⟨127, true, (169233/1000000)⟩, ⟨26, true, (106443/500000)⟩, ⟨569, true, (7441/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨349, true, (175529/250000)⟩, ⟨249, true, (175529/250000)⟩, ⟨236, true, (49123/500000)⟩, ⟨17, true, (139773/1000000)⟩, ⟨347, false, (261047/500000)⟩, ⟨127, true, (169233/1000000)⟩, ⟨26, true, (106443/500000)⟩, ⟨569, true, (7441/50000)⟩, ⟨469, true, (163061/1000000)⟩, ⟨267, true, (141191/1000000)⟩, ⟨579, true, (145859/1000000)⟩, ⟨479, true, (105293/500000)⟩, ⟨367, true, (60797/500000)⟩, ⟨378, true, (100387/500000)⟩, ⟨369, false, (281797/500000)⟩, ⟨346, true, (95189/1000000)⟩, ⟨457, true, (132047/1000000)⟩, ⟨179, true, (95091/1000000)⟩, ⟨237, true, (100183/1000000)⟩, ⟨135, false, (179743/250000)⟩, ⟨13, true, (139761/1000000)⟩, ⟨123, true, (111643/1000000)⟩, ⟨357, true, (28737/250000)⟩, ⟨147, true, (157969/1000000)⟩, ⟨149, true, (53881/500000)⟩, ⟨129, true, (98987/1000000)⟩, ⟨358, true, (42377/250000)⟩, ⟨234, true, (111643/1000000)⟩, ⟨29, true, (23867/200000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 38, 39, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 1, [6, 65, 58], ⟨24, true, (199443/500000)⟩⟩, ⟨.polynomial 48, [65, 64, 17], ⟨45, true, (318047/1000000)⟩⟩, ⟨.polynomial 50, [5, 63, 47], ⟨16, true, (325773/1000000)⟩⟩, ⟨.polynomial 51, [61, 12, 52], ⟨247, true, (327191/1000000)⟩⟩, ⟨.polynomial 61, [19, 58, 55], ⟨345, true, (281189/1000000)⟩⟩, ⟨.polynomial 53, [27, 58, 15], ⟨359, true, (353807/1000000)⟩⟩, ⟨.polynomial 54, [19, 59, 49], ⟨389, true, (193387/500000)⟩⟩, ⟨.polynomial 6, [75, 8, 35, 34, 49], ⟨239, true, (113941/1000000)⟩⟩]
def state30 : List Endpoint := [⟨239, true, (113941/1000000)⟩, ⟨389, true, (193387/500000)⟩, ⟨359, true, (353807/1000000)⟩, ⟨345, true, (281189/1000000)⟩, ⟨247, true, (327191/1000000)⟩, ⟨16, true, (325773/1000000)⟩, ⟨45, true, (318047/1000000)⟩, ⟨24, true, (199443/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [7, 33, 75, 9, 46], ⟨29, true, (23909/200000)⟩⟩, ⟨.polynomial 8, [77, 35, 75, 69, 50], ⟨235, true, (125979/1000000)⟩⟩, ⟨.polynomial 9, [70, 10, 2, 65, 42], ⟨234, true, (1746/15625)⟩⟩, ⟨.polynomial 10, [6, 4, 66, 5, 44], ⟨358, true, (10723/62500)⟩⟩, ⟨.polynomial 62, [1, 20, 70, 12, 49], ⟨346, true, (47643/500000)⟩⟩, ⟨.polynomial 55, [69, 62, 0, 36, 17], ⟨146, true, (152451/1000000)⟩⟩, ⟨.polynomial 56, [1, 25, 14, 63, 18], ⟨469, true, (327/2000)⟩⟩, ⟨.polynomial 14, [82, 39, 77, 74, 54], ⟨129, true, (99023/1000000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (99023/1000000)⟩, ⟨469, true, (327/2000)⟩, ⟨146, true, (152451/1000000)⟩, ⟨346, true, (47643/500000)⟩, ⟨358, true, (10723/62500)⟩, ⟨234, true, (1746/15625)⟩, ⟨235, true, (125979/1000000)⟩, ⟨29, true, (23909/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 15, [36, 40, 78, 72, 55], ⟨139, true, (26429/250000)⟩⟩, ⟨.polynomial 57, [73, 63, 0, 69, 36], ⟨149, true, (107929/1000000)⟩⟩, ⟨.polynomial 24, [4, 71, 63, 18, 67, 1, 32], ⟨147, true, (79229/500000)⟩⟩, ⟨.polynomial 58, [9, 30, 76, 19, 37, 69, 56], ⟨357, true, (23079/200000)⟩⟩, ⟨.polynomial 30, [2, 29, 4, 69, 21, 65, 58], ⟨679, true, (10239/100000)⟩⟩, ⟨.polynomial 32, [10, 38, 80, 74, 42, 32, 55], ⟨279, true, (56291/500000)⟩⟩, ⟨.polynomial 34, [86, 25, 3], ⟨14, true, (391231/1000000)⟩⟩, ⟨.polynomial 38, [80, 1, 33], ⟨259, true, (351441/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (351441/1000000)⟩, ⟨14, true, (391231/1000000)⟩, ⟨279, true, (56291/500000)⟩, ⟨679, true, (10239/100000)⟩, ⟨357, true, (23079/200000)⟩, ⟨147, true, (79229/500000)⟩, ⟨149, true, (107929/1000000)⟩, ⟨139, true, (26429/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [33, 2, 3], ⟨269, true, (356163/1000000)⟩⟩, ⟨.polynomial 63, [12, 79, 76], ⟨345, true, (140643/500000)⟩⟩, ⟨.polynomial 64, [13, 38, 75], ⟨347, true, (7747/25000)⟩⟩, ⟨.polynomial 65, [7, 80, 37], ⟨359, true, (177127/500000)⟩⟩, ⟨.polynomial 42, [40, 81, 7], ⟨369, true, (39623/125000)⟩⟩, ⟨.polynomial 60, [6, 69], ⟨15, true, (701/5000)⟩⟩, ⟨.polynomial 44, [19], ⟨123, true, (1746/15625)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (701/5000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (701/5000)⟩, ⟨123, true, (1746/15625)⟩, ⟨15, true, (701/5000)⟩, ⟨369, true, (39623/125000)⟩, ⟨359, true, (177127/500000)⟩, ⟨347, true, (7747/25000)⟩, ⟨345, true, (140643/500000)⟩, ⟨269, true, (356163/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [6], ⟨135, false, (359357/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [73, 49, 96, 97, 101, 22, 23], ⟨237, true, (12541/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [74, 50, 97, 98, 96, 16, 80], ⟨179, true, (19023/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [65, 80, 96, 38, 33, 87, 86], ⟨457, true, (66031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [73, 21, 11, 94, 25, 36], ⟨346, true, (47671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [74, 22, 12, 95, 29, 70], ⟨369, false, (140699/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 49, 16, 34, 98, 93, 31], ⟨378, true, (25333/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [75, 49, 17, 96, 41, 93, 10], ⟨367, true, (121679/1000000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (121679/1000000)⟩, ⟨378, true, (25333/125000)⟩, ⟨369, false, (140699/250000)⟩, ⟨346, true, (47671/500000)⟩, ⟨457, true, (66031/500000)⟩, ⟨179, true, (19023/200000)⟩, ⟨237, true, (12541/125000)⟩, ⟨135, false, (359357/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨367, true, (121679/1000000)⟩, ⟨378, true, (25333/125000)⟩, ⟨369, false, (140699/250000)⟩, ⟨346, true, (47671/500000)⟩, ⟨457, true, (66031/500000)⟩, ⟨179, true, (19023/200000)⟩, ⟨237, true, (12541/125000)⟩, ⟨135, false, (359357/500000)⟩, ⟨13, true, (701/5000)⟩, ⟨123, true, (1746/15625)⟩, ⟨369, true, (39623/125000)⟩, ⟨359, true, (177127/500000)⟩, ⟨347, true, (7747/25000)⟩, ⟨259, true, (351441/1000000)⟩, ⟨679, true, (10239/100000)⟩, ⟨357, true, (23079/200000)⟩, ⟨147, true, (79229/500000)⟩, ⟨149, true, (107929/1000000)⟩, ⟨129, true, (99023/1000000)⟩, ⟨469, true, (327/2000)⟩, ⟨358, true, (10723/62500)⟩, ⟨234, true, (1746/15625)⟩, ⟨29, true, (23909/200000)⟩, ⟨239, true, (113941/1000000)⟩, ⟨247, true, (327191/1000000)⟩, ⟨16, true, (325773/1000000)⟩, ⟨24, true, (199443/500000)⟩, ⟨349, true, (175529/250000)⟩, ⟨249, true, (175529/250000)⟩, ⟨347, false, (261047/500000)⟩, ⟨127, true, (169233/1000000)⟩, ⟨569, true, (7441/50000)⟩, ⟨267, true, (141191/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 20, 21, 22, 24, 25, 28, 29, 31, 32, 36, 37, 39, 40, 41, 44, 45, 47, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [33, 49, 32, 30, 28, 17, 19], ⟨479, true, (52737/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 50, 33, 31, 14, 51, 32], ⟨579, true, (146341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 57, 60, 5, 8, 26, 63], ⟨267, true, (141297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [32, 56, 3, 6, 30, 2], ⟨469, true, (163589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [33, 57, 4, 7, 15, 58, 2], ⟨569, true, (149277/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [42, 1, 15, 8, 77, 31, 27], ⟨26, true, (26687/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 5, 63, 18, 15, 69, 24], ⟨127, true, (169287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [44, 6, 64, 19, 44], ⟨347, false, (130433/250000)⟩⟩]
def state35 : List Endpoint := [⟨347, false, (130433/250000)⟩, ⟨127, true, (169287/1000000)⟩, ⟨26, true, (26687/125000)⟩, ⟨569, true, (149277/1000000)⟩, ⟨469, true, (163589/1000000)⟩, ⟨267, true, (141297/1000000)⟩, ⟨579, true, (146341/1000000)⟩, ⟨479, true, (52737/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [10, 22, 65, 8, 16, 33, 74], ⟨17, true, (35013/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [44, 57, 5, 61, 30, 73, 32], ⟨236, true, (983/10000)⟩⟩, ⟨.polynomial 47, [63, 24], ⟨249, true, (4389/6250)⟩⟩, ⟨.polynomial 0, [64, 25], ⟨349, true, (4389/6250)⟩⟩, ⟨.polynomial 1, [6, 81, 74], ⟨24, true, (49937/125000)⟩⟩, ⟨.polynomial 48, [81, 80, 17], ⟨45, true, (159031/500000)⟩⟩, ⟨.polynomial 50, [5, 79, 63], ⟨16, true, (81513/250000)⟩⟩, ⟨.polynomial 51, [77, 12, 68], ⟨247, true, (327297/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (327297/1000000)⟩, ⟨16, true, (81513/250000)⟩, ⟨45, true, (159031/500000)⟩, ⟨24, true, (49937/125000)⟩, ⟨349, true, (4389/6250)⟩, ⟨249, true, (4389/6250)⟩, ⟨236, true, (983/10000)⟩, ⟨17, true, (35013/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [19, 74, 71], ⟨345, true, (140671/500000)⟩⟩, ⟨.polynomial 53, [32, 74, 15], ⟨359, true, (22171/62500)⟩⟩, ⟨.polynomial 54, [19, 75, 65], ⟨389, true, (48583/125000)⟩⟩, ⟨.polynomial 6, [91, 8, 41, 40, 65], ⟨239, true, (114009/1000000)⟩⟩, ⟨.polynomial 7, [7, 38, 91, 9, 62], ⟨29, true, (29911/250000)⟩⟩, ⟨.polynomial 8, [93, 41, 91, 85, 66], ⟨235, true, (31587/250000)⟩⟩, ⟨.polynomial 9, [86, 10, 2, 81, 58], ⟨234, true, (11177/100000)⟩⟩, ⟨.polynomial 10, [6, 4, 82, 5, 60], ⟨358, true, (43097/250000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (43097/250000)⟩, ⟨234, true, (11177/100000)⟩, ⟨235, true, (31587/250000)⟩, ⟨29, true, (29911/250000)⟩, ⟨239, true, (114009/1000000)⟩, ⟨389, true, (48583/125000)⟩, ⟨359, true, (22171/62500)⟩, ⟨345, true, (140671/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [1, 20, 86, 12, 65], ⟨346, true, (95371/1000000)⟩⟩, ⟨.polynomial 55, [85, 78, 0, 41, 17], ⟨146, true, (4771/31250)⟩⟩, ⟨.polynomial 56, [1, 25, 14, 79, 18], ⟨469, true, (20467/125000)⟩⟩, ⟨.polynomial 14, [98, 44, 93, 90, 70], ⟨129, true, (24761/250000)⟩⟩, ⟨.polynomial 15, [36, 45, 94, 88, 71], ⟨139, true, (105809/1000000)⟩⟩, ⟨.polynomial 57, [89, 79, 0, 85, 36], ⟨149, true, (6749/62500)⟩⟩, ⟨.polynomial 24, [4, 87, 79, 18, 83, 1, 32], ⟨147, true, (31751/200000)⟩⟩, ⟨.polynomial 58, [9, 30, 92, 19, 37, 85, 72], ⟨357, true, (28891/250000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (28891/250000)⟩, ⟨147, true, (31751/200000)⟩, ⟨149, true, (6749/62500)⟩, ⟨139, true, (105809/1000000)⟩, ⟨129, true, (24761/250000)⟩, ⟨469, true, (20467/125000)⟩, ⟨146, true, (4771/31250)⟩, ⟨346, true, (95371/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨357, true, (28891/250000)⟩, ⟨147, true, (31751/200000)⟩, ⟨149, true, (6749/62500)⟩, ⟨129, true, (24761/250000)⟩, ⟨469, true, (20467/125000)⟩, ⟨346, true, (95371/1000000)⟩, ⟨358, true, (43097/250000)⟩, ⟨234, true, (11177/100000)⟩, ⟨235, true, (31587/250000)⟩, ⟨29, true, (29911/250000)⟩, ⟨239, true, (114009/1000000)⟩, ⟨389, true, (48583/125000)⟩, ⟨247, true, (327297/1000000)⟩, ⟨16, true, (81513/250000)⟩, ⟨45, true, (159031/500000)⟩, ⟨24, true, (49937/125000)⟩, ⟨349, true, (4389/6250)⟩, ⟨249, true, (4389/6250)⟩, ⟨236, true, (983/10000)⟩, ⟨17, true, (35013/250000)⟩, ⟨347, false, (130433/250000)⟩, ⟨127, true, (169287/1000000)⟩, ⟨569, true, (149277/1000000)⟩, ⟨267, true, (141297/1000000)⟩, ⟨579, true, (146341/1000000)⟩, ⟨479, true, (52737/250000)⟩, ⟨367, true, (121679/1000000)⟩, ⟨457, true, (66031/500000)⟩, ⟨179, true, (19023/200000)⟩, ⟨123, true, (1746/15625)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 36, 37, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [2, 23, 3, 50, 17, 46, 39], ⟨679, true, (102427/1000000)⟩⟩, ⟨.polynomial 32, [8, 29, 61, 55, 30, 26, 36], ⟨279, true, (112659/1000000)⟩⟩, ⟨.polynomial 34, [67, 21, 3], ⟨14, true, (391807/1000000)⟩⟩, ⟨.polynomial 38, [61, 1, 27], ⟨259, true, (44/125)⟩⟩, ⟨.polynomial 59, [27, 2, 3], ⟨269, true, (356383/1000000)⟩⟩, ⟨.polynomial 63, [10, 60, 57], ⟨345, true, (281371/1000000)⟩⟩, ⟨.polynomial 64, [11, 32, 56], ⟨347, true, (6201/20000)⟩⟩, ⟨.polynomial 65, [7, 61, 31], ⟨359, true, (70981/200000)⟩⟩]
def state39 : List Endpoint := [⟨359, true, (70981/200000)⟩, ⟨347, true, (6201/20000)⟩, ⟨345, true, (281371/1000000)⟩, ⟨269, true, (356383/1000000)⟩, ⟨259, true, (44/125)⟩, ⟨14, true, (391807/1000000)⟩, ⟨279, true, (112659/1000000)⟩, ⟨679, true, (102427/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [34, 62, 7], ⟨369, true, (158553/500000)⟩⟩, ⟨.polynomial 60, [6, 50], ⟨15, true, (70203/500000)⟩⟩, ⟨.polynomial 44, [17], ⟨123, true, (11177/100000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (70203/500000)⟩⟩, ⟨.polynomial 46, [6], ⟨135, false, (718629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 40, 77, 78, 82, 20, 21], ⟨237, true, (3137/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 41, 78, 79, 77, 16, 61], ⟨179, true, (47561/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [46, 61, 77, 34, 29, 68, 67], ⟨457, true, (4127/31250)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (4127/31250)⟩, ⟨179, true, (47561/500000)⟩, ⟨237, true, (3137/31250)⟩, ⟨135, false, (718629/1000000)⟩, ⟨13, true, (70203/500000)⟩, ⟨123, true, (11177/100000)⟩, ⟨15, true, (70203/500000)⟩, ⟨369, true, (158553/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 20, 11, 75, 23, 32], ⟨346, true, (9539/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [55, 21, 12, 76, 27, 51], ⟨369, false, (56253/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 43, 16, 30, 79, 74, 29], ⟨378, true, (40681/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [56, 43, 17, 77, 37, 74, 10], ⟨367, true, (30427/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [50, 66, 43, 41, 37, 22, 24], ⟨479, true, (211067/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 67, 44, 42, 17, 68, 43], ⟨579, true, (18319/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 74, 77, 5, 8, 34, 80], ⟨267, true, (141329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [43, 73, 3, 6, 39, 2], ⟨469, true, (81883/500000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (81883/500000)⟩, ⟨267, true, (141329/1000000)⟩, ⟨579, true, (18319/125000)⟩, ⟨479, true, (211067/1000000)⟩, ⟨367, true, (30427/250000)⟩, ⟨378, true, (40681/200000)⟩, ⟨369, false, (56253/100000)⟩, ⟨346, true, (9539/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [44, 74, 4, 7, 16, 75, 2], ⟨569, true, (37369/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [59, 1, 16, 8, 94, 40, 34], ⟨26, true, (213789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [60, 5, 80, 19, 15, 86, 29], ⟨127, true, (169309/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [61, 6, 81, 20, 61], ⟨347, false, (521613/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [10, 27, 82, 8, 16, 41, 91], ⟨17, true, (140161/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [61, 74, 5, 78, 36, 90, 39], ⟨236, true, (98313/1000000)⟩⟩, ⟨.polynomial 47, [80, 29], ⟨249, true, (702277/1000000)⟩⟩, ⟨.polynomial 0, [81, 30], ⟨349, true, (702277/1000000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (702277/1000000)⟩, ⟨249, true, (702277/1000000)⟩, ⟨236, true, (98313/1000000)⟩, ⟨17, true, (140161/1000000)⟩, ⟨347, false, (521613/1000000)⟩, ⟨127, true, (169309/1000000)⟩, ⟨26, true, (213789/1000000)⟩, ⟨569, true, (37369/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨349, true, (702277/1000000)⟩, ⟨249, true, (702277/1000000)⟩, ⟨236, true, (98313/1000000)⟩, ⟨17, true, (140161/1000000)⟩, ⟨347, false, (521613/1000000)⟩, ⟨127, true, (169309/1000000)⟩, ⟨26, true, (213789/1000000)⟩, ⟨569, true, (37369/250000)⟩, ⟨469, true, (81883/500000)⟩, ⟨267, true, (141329/1000000)⟩, ⟨579, true, (18319/125000)⟩, ⟨479, true, (211067/1000000)⟩, ⟨367, true, (30427/250000)⟩, ⟨378, true, (40681/200000)⟩, ⟨369, false, (56253/100000)⟩, ⟨346, true, (9539/100000)⟩, ⟨457, true, (4127/31250)⟩, ⟨179, true, (47561/500000)⟩, ⟨237, true, (3137/31250)⟩, ⟨135, false, (718629/1000000)⟩, ⟨13, true, (70203/500000)⟩, ⟨123, true, (11177/100000)⟩, ⟨357, true, (28891/250000)⟩, ⟨147, true, (31751/200000)⟩, ⟨149, true, (6749/62500)⟩, ⟨129, true, (24761/250000)⟩, ⟨358, true, (43097/250000)⟩, ⟨234, true, (11177/100000)⟩, ⟨29, true, (29911/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 38, 39, 41, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 1, [6, 64, 57], ⟨24, true, (399789/1000000)⟩⟩, ⟨.polynomial 50, [4, 61, 45], ⟨16, true, (326161/1000000)⟩⟩, ⟨.polynomial 51, [59, 11, 50], ⟨247, true, (327329/1000000)⟩⟩, ⟨.polynomial 61, [18, 56, 53], ⟨345, true, (28139/100000)⟩⟩, ⟨.polynomial 53, [26, 56, 14], ⟨359, true, (88779/250000)⟩⟩, ⟨.polynomial 54, [18, 57, 47], ⟨389, true, (77881/200000)⟩⟩, ⟨.polynomial 6, [73, 7, 34, 33, 47], ⟨239, true, (22807/200000)⟩⟩, ⟨.polynomial 7, [6, 32, 73, 8, 44], ⟨29, true, (119691/1000000)⟩⟩]
def state43 : List Endpoint := [⟨29, true, (119691/1000000)⟩, ⟨239, true, (22807/200000)⟩, ⟨389, true, (77881/200000)⟩, ⟨359, true, (88779/250000)⟩, ⟨345, true, (28139/100000)⟩, ⟨247, true, (327329/1000000)⟩, ⟨16, true, (326161/1000000)⟩, ⟨24, true, (399789/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [75, 34, 73, 67, 48], ⟨235, true, (63247/500000)⟩⟩, ⟨.polynomial 9, [68, 9, 2, 63, 40], ⟨234, true, (111779/1000000)⟩⟩, ⟨.polynomial 10, [6, 4, 64, 5, 42], ⟨358, true, (86353/500000)⟩⟩, ⟨.polynomial 62, [1, 19, 68, 11, 47], ⟨346, true, (95399/1000000)⟩⟩, ⟨.polynomial 55, [67, 60, 0, 35, 16], ⟨146, true, (15277/100000)⟩⟩, ⟨.polynomial 56, [1, 24, 13, 61, 17], ⟨469, true, (163813/1000000)⟩⟩, ⟨.polynomial 14, [80, 38, 75, 72, 52], ⟨129, true, (99051/1000000)⟩⟩, ⟨.polynomial 15, [35, 39, 76, 70, 53], ⟨139, true, (105849/1000000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (105849/1000000)⟩, ⟨129, true, (99051/1000000)⟩, ⟨469, true, (163813/1000000)⟩, ⟨146, true, (15277/100000)⟩, ⟨346, true, (95399/1000000)⟩, ⟨358, true, (86353/500000)⟩, ⟨234, true, (111779/1000000)⟩, ⟨235, true, (63247/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [71, 61, 0, 67, 35], ⟨149, true, (27001/250000)⟩⟩, ⟨.polynomial 24, [4, 69, 61, 17, 65, 1, 31], ⟨147, true, (158859/1000000)⟩⟩, ⟨.polynomial 58, [9, 29, 74, 18, 36, 67, 54], ⟨357, true, (57813/500000)⟩⟩, ⟨.polynomial 30, [2, 28, 4, 67, 20, 63, 56], ⟨679, true, (102439/1000000)⟩⟩, ⟨.polynomial 32, [10, 37, 78, 72, 41, 31, 53], ⟨279, true, (56341/500000)⟩⟩, ⟨.polynomial 34, [84, 24, 3], ⟨14, true, (19601/50000)⟩⟩, ⟨.polynomial 38, [78, 1, 32], ⟨259, true, (176117/500000)⟩⟩, ⟨.polynomial 59, [32, 2, 3], ⟨269, true, (7129/20000)⟩⟩]
def state45 : List Endpoint := [⟨269, true, (7129/20000)⟩, ⟨259, true, (176117/500000)⟩, ⟨14, true, (19601/50000)⟩, ⟨279, true, (56341/500000)⟩, ⟨679, true, (102439/1000000)⟩, ⟨357, true, (57813/500000)⟩, ⟨147, true, (158859/1000000)⟩, ⟨149, true, (27001/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [12, 77, 74], ⟨345, true, (281399/1000000)⟩⟩, ⟨.polynomial 64, [13, 37, 73], ⟨347, true, (310107/1000000)⟩⟩, ⟨.polynomial 65, [7, 78, 36], ⟨359, true, (177589/500000)⟩⟩, ⟨.polynomial 42, [39, 79, 7], ⟨369, true, (317147/1000000)⟩⟩, ⟨.polynomial 60, [6, 67], ⟨15, true, (70241/500000)⟩⟩, ⟨.polynomial 44, [19], ⟨123, true, (111779/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (70241/500000)⟩⟩, ⟨.polynomial 46, [6], ⟨135, false, (718601/1000000)⟩⟩]
def state46 : List Endpoint := [⟨135, false, (718601/1000000)⟩, ⟨13, true, (70241/500000)⟩, ⟨123, true, (111779/1000000)⟩, ⟨15, true, (70241/500000)⟩, ⟨369, true, (317147/1000000)⟩, ⟨359, true, (177589/500000)⟩, ⟨347, true, (310107/1000000)⟩, ⟨345, true, (281399/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [71, 48, 94, 95, 99, 22, 23], ⟨237, true, (50203/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 49, 95, 96, 94, 16, 78], ⟨179, true, (761/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [70, 20, 10, 91, 24, 34], ⟨346, true, (19081/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [71, 21, 11, 92, 28, 67], ⟨369, false, (562443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 47, 15, 33, 95, 90, 30], ⟨378, true, (203693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [72, 47, 16, 93, 39, 90, 9], ⟨367, true, (121717/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [67, 82, 47, 43, 39, 21, 24], ⟨479, true, (105553/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [68, 83, 48, 44, 16, 84, 46], ⟨579, true, (73321/500000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (73321/500000)⟩, ⟨479, true, (105553/500000)⟩, ⟨367, true, (121717/1000000)⟩, ⟨378, true, (203693/1000000)⟩, ⟨369, false, (562443/1000000)⟩, ⟨346, true, (19081/200000)⟩, ⟨179, true, (761/8000)⟩, ⟨237, true, (50203/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (73321/500000)⟩, ⟨479, true, (105553/500000)⟩, ⟨367, true, (121717/1000000)⟩, ⟨378, true, (203693/1000000)⟩, ⟨369, false, (562443/1000000)⟩, ⟨346, true, (19081/200000)⟩, ⟨179, true, (761/8000)⟩, ⟨237, true, (50203/500000)⟩, ⟨135, false, (718601/1000000)⟩, ⟨13, true, (70241/500000)⟩, ⟨123, true, (111779/1000000)⟩, ⟨369, true, (317147/1000000)⟩, ⟨359, true, (177589/500000)⟩, ⟨347, true, (310107/1000000)⟩, ⟨679, true, (102439/1000000)⟩, ⟨357, true, (57813/500000)⟩, ⟨147, true, (158859/1000000)⟩, ⟨149, true, (27001/250000)⟩, ⟨129, true, (99051/1000000)⟩, ⟨358, true, (86353/500000)⟩, ⟨234, true, (111779/1000000)⟩, ⟨29, true, (119691/1000000)⟩, ⟨239, true, (22807/200000)⟩, ⟨247, true, (327329/1000000)⟩, ⟨16, true, (326161/1000000)⟩, ⟨24, true, (399789/1000000)⟩, ⟨349, true, (702277/1000000)⟩, ⟨347, false, (521613/1000000)⟩, ⟨457, true, (4127/31250)⟩, ⟨126, false, (627687/1000000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 21, 22, 23, 25, 29, 30, 32, 33, 37, 38, 39, 40, 44, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [34, 50, 53, 5, 7, 23, 56], ⟨267, true, (7067/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [28, 49, 3, 6, 27, 2], ⟨469, true, (163823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [29, 50, 4, 7, 14, 51, 2], ⟨569, true, (29911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [35, 1, 14, 8, 70, 28, 24], ⟨26, true, (213923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [36, 5, 56, 17, 14, 62, 22], ⟨127, true, (169317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [37, 6, 57, 18, 37], ⟨347, false, (260787/500000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [10, 20, 58, 8, 15, 30, 67], ⟨17, true, (140201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [37, 50, 5, 54, 27, 66, 29], ⟨236, true, (98317/1000000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (98317/1000000)⟩, ⟨17, true, (140201/1000000)⟩, ⟨347, false, (260787/500000)⟩, ⟨127, true, (169317/1000000)⟩, ⟨26, true, (213923/1000000)⟩, ⟨569, true, (29911/200000)⟩, ⟨469, true, (163823/1000000)⟩, ⟨267, true, (7067/50000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [56, 22], ⟨249, true, (702289/1000000)⟩⟩, ⟨.polynomial 0, [57, 23], ⟨349, true, (702289/1000000)⟩⟩, ⟨.polynomial 1, [6, 74, 67], ⟨24, true, (399923/1000000)⟩⟩, ⟨.polynomial 50, [4, 71, 55], ⟨16, true, (326201/1000000)⟩⟩, ⟨.polynomial 51, [69, 11, 60], ⟨247, true, (16367/50000)⟩⟩, ⟨.polynomial 61, [18, 66, 63], ⟨345, true, (56281/200000)⟩⟩, ⟨.polynomial 53, [29, 66, 14], ⟨359, true, (88817/250000)⟩⟩, ⟨.polynomial 54, [18, 67, 57], ⟨389, true, (389693/1000000)⟩⟩]
def state49 : List Endpoint := [⟨389, true, (389693/1000000)⟩, ⟨359, true, (88817/250000)⟩, ⟨345, true, (56281/200000)⟩, ⟨247, true, (16367/50000)⟩, ⟨16, true, (326201/1000000)⟩, ⟨24, true, (399923/1000000)⟩, ⟨349, true, (702289/1000000)⟩, ⟨249, true, (702289/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [83, 7, 37, 36, 57], ⟨239, true, (57023/500000)⟩⟩, ⟨.polynomial 7, [6, 35, 83, 8, 54], ⟨29, true, (11971/100000)⟩⟩, ⟨.polynomial 8, [85, 37, 83, 77, 58], ⟨235, true, (126551/1000000)⟩⟩, ⟨.polynomial 9, [78, 9, 2, 73, 50], ⟨234, true, (55891/500000)⟩⟩, ⟨.polynomial 10, [6, 4, 74, 5, 52], ⟨358, true, (172829/1000000)⟩⟩, ⟨.polynomial 62, [1, 19, 78, 11, 57], ⟨346, true, (5963/62500)⟩⟩, ⟨.polynomial 55, [77, 70, 0, 38, 16], ⟨146, true, (152803/1000000)⟩⟩, ⟨.polynomial 56, [1, 24, 13, 71, 17], ⟨469, true, (81919/500000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (81919/500000)⟩, ⟨146, true, (152803/1000000)⟩, ⟨346, true, (5963/62500)⟩, ⟨358, true, (172829/1000000)⟩, ⟨234, true, (55891/500000)⟩, ⟨235, true, (126551/1000000)⟩, ⟨29, true, (11971/100000)⟩, ⟨239, true, (57023/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 14, [90, 41, 85, 82, 62], ⟨129, true, (99053/1000000)⟩⟩, ⟨.polynomial 15, [34, 42, 86, 80, 63], ⟨139, true, (13233/125000)⟩⟩, ⟨.polynomial 57, [81, 71, 0, 77, 34], ⟨149, true, (108011/1000000)⟩⟩, ⟨.polynomial 24, [4, 79, 71, 17, 75, 1, 31], ⟨147, true, (79447/500000)⟩⟩, ⟨.polynomial 58, [9, 29, 84, 18, 35, 77, 64], ⟨357, true, (115649/1000000)⟩⟩, ⟨.polynomial 30, [2, 28, 4, 77, 20, 73, 66], ⟨679, true, (102443/1000000)⟩⟩, ⟨.polynomial 32, [10, 36, 88, 82, 40, 31, 63], ⟨279, true, (11269/100000)⟩⟩, ⟨.polynomial 34, [94, 24, 3], ⟨14, true, (78419/200000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (78419/200000)⟩, ⟨279, true, (11269/100000)⟩, ⟨679, true, (102443/1000000)⟩, ⟨357, true, (115649/1000000)⟩, ⟨147, true, (79447/500000)⟩, ⟨149, true, (108011/1000000)⟩, ⟨139, true, (13233/125000)⟩, ⟨129, true, (99053/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨14, true, (78419/200000)⟩, ⟨279, true, (11269/100000)⟩, ⟨679, true, (102443/1000000)⟩, ⟨357, true, (115649/1000000)⟩, ⟨147, true, (79447/500000)⟩, ⟨149, true, (108011/1000000)⟩, ⟨129, true, (99053/1000000)⟩, ⟨469, true, (81919/500000)⟩, ⟨346, true, (5963/62500)⟩, ⟨358, true, (172829/1000000)⟩, ⟨234, true, (55891/500000)⟩, ⟨235, true, (126551/1000000)⟩, ⟨29, true, (11971/100000)⟩, ⟨239, true, (57023/500000)⟩, ⟨389, true, (389693/1000000)⟩, ⟨247, true, (16367/50000)⟩, ⟨16, true, (326201/1000000)⟩, ⟨349, true, (702289/1000000)⟩, ⟨249, true, (702289/1000000)⟩, ⟨236, true, (98317/1000000)⟩, ⟨347, false, (260787/500000)⟩, ⟨127, true, (169317/1000000)⟩, ⟨569, true, (29911/200000)⟩, ⟨267, true, (7067/50000)⟩, ⟨579, true, (73321/500000)⟩, ⟨479, true, (105553/500000)⟩, ⟨367, true, (121717/1000000)⟩, ⟨457, true, (4127/31250)⟩, ⟨126, false, (627687/1000000)⟩, ⟨489, false, (43867372789/63001000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨38, false, (26105671/50200000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (26747/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [55, 1, 24], ⟨259, true, (88083/250000)⟩⟩, ⟨.polynomial 59, [24, 2, 3], ⟨269, true, (356473/1000000)⟩⟩, ⟨.polynomial 63, [10, 54, 51], ⟨345, true, (4397/15625)⟩⟩, ⟨.polynomial 64, [11, 29, 50], ⟨347, true, (2481/8000)⟩⟩, ⟨.polynomial 65, [7, 55, 28], ⟨359, true, (355291/1000000)⟩⟩, ⟨.polynomial 42, [31, 56, 7], ⟨369, true, (7929/25000)⟩⟩, ⟨.polynomial 60, [6, 44], ⟨15, true, (140509/1000000)⟩⟩, ⟨.polynomial 44, [17], ⟨123, true, (55891/500000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (55891/500000)⟩, ⟨15, true, (140509/1000000)⟩, ⟨369, true, (7929/25000)⟩, ⟨359, true, (355291/1000000)⟩, ⟨347, true, (2481/8000)⟩, ⟨345, true, (4397/15625)⟩, ⟨269, true, (356473/1000000)⟩, ⟨259, true, (88083/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [1], ⟨13, true, (140509/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨135, false, (11228/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [48, 37, 71, 72, 75, 20, 21], ⟨237, true, (50207/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [49, 38, 72, 73, 71, 16, 55], ⟨179, true, (47563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [47, 19, 10, 68, 22, 29], ⟨346, true, (9541/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [48, 20, 11, 69, 26, 44], ⟨369, false, (281207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 39, 15, 29, 72, 67, 28], ⟨378, true, (50951/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [49, 39, 16, 70, 34, 67, 9], ⟨367, true, (121721/1000000)⟩⟩]
def state53 : List Endpoint := [⟨367, true, (121721/1000000)⟩, ⟨378, true, (50951/250000)⟩, ⟨369, false, (281207/500000)⟩, ⟨346, true, (9541/100000)⟩, ⟨179, true, (47563/500000)⟩, ⟨237, true, (50207/500000)⟩, ⟨135, false, (11228/15625)⟩, ⟨13, true, (140509/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [44, 59, 39, 37, 34, 21, 23], ⟨479, true, (2639/12500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [45, 60, 40, 38, 16, 61, 39], ⟨579, true, (73339/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [51, 67, 70, 5, 7, 33, 73], ⟨267, true, (4417/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [39, 66, 3, 6, 36, 2], ⟨469, true, (81921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, false⟩, [40, 67, 4, 7, 15, 68, 2], ⟨569, true, (149587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [52, 4, 72, 17, 13, 78, 27], ⟨127, true, (169319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [53, 5, 73, 18, 53], ⟨347, false, (13039/25000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [9, 25, 74, 7, 14, 39, 83], ⟨17, true, (28043/200000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (28043/200000)⟩, ⟨347, false, (13039/25000)⟩, ⟨127, true, (169319/1000000)⟩, ⟨569, true, (149587/1000000)⟩, ⟨469, true, (81921/500000)⟩, ⟨267, true, (4417/31250)⟩, ⟨579, true, (73339/500000)⟩, ⟨479, true, (2639/12500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,8), 6, 2,3, false⟩, [53, 66, 4, 70, 34, 82, 37], ⟨236, true, (98319/1000000)⟩⟩, ⟨.polynomial 47, [72, 27], ⟨249, true, (702293/1000000)⟩⟩, ⟨.polynomial 0, [73, 28], ⟨349, true, (702293/1000000)⟩⟩, ⟨.polynomial 50, [3, 86, 70], ⟨16, true, (65243/200000)⟩⟩, ⟨.polynomial 51, [84, 9, 75], ⟨247, true, (20459/62500)⟩⟩, ⟨.polynomial 54, [14, 80, 70], ⟨389, true, (97451/250000)⟩⟩, ⟨.polynomial 6, [95, 4, 42, 40, 70], ⟨239, true, (2281/20000)⟩⟩, ⟨.polynomial 8, [96, 40, 94, 89, 70], ⟨235, true, (126573/1000000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (126573/1000000)⟩, ⟨239, true, (2281/20000)⟩, ⟨389, true, (97451/250000)⟩, ⟨247, true, (20459/62500)⟩, ⟨16, true, (65243/200000)⟩, ⟨349, true, (702293/1000000)⟩, ⟨249, true, (702293/1000000)⟩, ⟨236, true, (98319/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨235, true, (126573/1000000)⟩, ⟨239, true, (2281/20000)⟩, ⟨389, true, (97451/250000)⟩, ⟨247, true, (20459/62500)⟩, ⟨16, true, (65243/200000)⟩, ⟨349, true, (702293/1000000)⟩, ⟨249, true, (702293/1000000)⟩, ⟨236, true, (98319/1000000)⟩, ⟨17, true, (28043/200000)⟩, ⟨347, false, (13039/25000)⟩, ⟨127, true, (169319/1000000)⟩, ⟨569, true, (149587/1000000)⟩, ⟨469, true, (81921/500000)⟩, ⟨267, true, (4417/31250)⟩, ⟨579, true, (73339/500000)⟩, ⟨479, true, (2639/12500)⟩, ⟨367, true, (121721/1000000)⟩, ⟨369, false, (281207/500000)⟩, ⟨179, true, (47563/500000)⟩, ⟨237, true, (50207/500000)⟩, ⟨135, false, (11228/15625)⟩, ⟨13, true, (140509/1000000)⟩, ⟨123, true, (55891/500000)⟩, ⟨147, true, (79447/500000)⟩, ⟨149, true, (108011/1000000)⟩, ⟨457, true, (4127/31250)⟩, ⟨126, false, (627687/1000000)⟩, ⟨389, false, (4261788255903/6275000000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23253/50000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411891945741/627500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 36, 37, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 9, [53, 5, 1, 48, 27], ⟨234, true, (111783/1000000)⟩⟩, ⟨.polynomial 62, [0, 13, 52, 6, 33], ⟨346, true, (95411/1000000)⟩⟩, ⟨.polynomial 55, [51, 44, 0, 25, 11], ⟨146, true, (30563/200000)⟩⟩, ⟨.polynomial 56, [1, 18, 8, 45, 12], ⟨469, true, (163847/1000000)⟩⟩, ⟨.polynomial 14, [61, 28, 58, 56, 38], ⟨129, true, (49527/500000)⟩⟩, ⟨.polynomial 15, [26, 29, 59, 54, 39], ⟨139, true, (105869/1000000)⟩⟩, ⟨.polynomial 57, [55, 45, 0, 51, 26], ⟨149, true, (108013/1000000)⟩⟩, ⟨.polynomial 24, [4, 53, 45, 12, 49, 1, 24], ⟨147, true, (31781/200000)⟩⟩]
def state56 : List Endpoint := [⟨147, true, (31781/200000)⟩, ⟨149, true, (108013/1000000)⟩, ⟨139, true, (105869/1000000)⟩, ⟨129, true, (49527/500000)⟩, ⟨469, true, (163847/1000000)⟩, ⟨146, true, (30563/200000)⟩, ⟨346, true, (95411/1000000)⟩, ⟨234, true, (111783/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [8, 23, 58, 13, 27, 51, 40], ⟨357, true, (57829/500000)⟩⟩, ⟨.polynomial 30, [2, 22, 4, 51, 15, 47, 42], ⟨679, true, (25611/250000)⟩⟩, ⟨.polynomial 32, [9, 28, 62, 56, 32, 25, 39], ⟨279, true, (112693/1000000)⟩⟩, ⟨.polynomial 34, [67, 19, 3], ⟨14, true, (9803/25000)⟩⟩, ⟨.polynomial 38, [62, 1, 26], ⟨259, true, (352371/1000000)⟩⟩, ⟨.polynomial 59, [26, 2, 3], ⟨269, true, (356481/1000000)⟩⟩, ⟨.polynomial 63, [12, 61, 58], ⟨345, true, (281411/1000000)⟩⟩, ⟨.polynomial 64, [13, 31, 57], ⟨347, true, (77533/250000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (77533/250000)⟩, ⟨345, true, (281411/1000000)⟩, ⟨269, true, (356481/1000000)⟩, ⟨259, true, (352371/1000000)⟩, ⟨14, true, (9803/25000)⟩, ⟨279, true, (112693/1000000)⟩, ⟨679, true, (25611/250000)⟩, ⟨357, true, (57829/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 42, [32, 62, 6], ⟨369, true, (63433/200000)⟩⟩, ⟨.polynomial 60, [5, 52], ⟨15, true, (70259/500000)⟩⟩, ⟨.polynomial 44, [17], ⟨123, true, (111783/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨13, true, (70259/500000)⟩⟩, ⟨.polynomial 46, [5], ⟨135, false, (718589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [56, 46, 76, 77, 79, 20, 21], ⟨237, true, (100417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [57, 47, 77, 78, 76, 15, 61], ⟨179, true, (95127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [55, 19, 9, 74, 22, 28], ⟨346, true, (23853/250000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (23853/250000)⟩, ⟨179, true, (95127/1000000)⟩, ⟨237, true, (100417/1000000)⟩, ⟨135, false, (718589/1000000)⟩, ⟨13, true, (70259/500000)⟩, ⟨123, true, (111783/1000000)⟩, ⟨15, true, (70259/500000)⟩, ⟨369, true, (63433/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, false⟩, [56, 20, 10, 75, 25, 52], ⟨369, false, (140601/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 40, 14, 28, 78, 73, 27], ⟨378, true, (203847/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [57, 40, 15, 76, 33, 73, 9], ⟨367, true, (60861/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [53, 65, 40, 37, 33, 20, 23], ⟨479, true, (52781/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [54, 66, 41, 38, 15, 67, 39], ⟨579, true, (146693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 73, 76, 5, 7, 32, 79], ⟨267, true, (28269/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [58, 2, 76, 14, 58], ⟨347, false, (130389/250000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 0,1, true⟩, [6, 21, 77, 4, 11, 35, 85], ⟨17, true, (7011/50000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (7011/50000)⟩, ⟨347, false, (130389/250000)⟩, ⟨267, true, (28269/200000)⟩, ⟨579, true, (146693/1000000)⟩, ⟨479, true, (52781/250000)⟩, ⟨367, true, (60861/500000)⟩, ⟨378, true, (203847/1000000)⟩, ⟨369, false, (140601/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨17, true, (7011/50000)⟩, ⟨347, false, (130389/250000)⟩, ⟨267, true, (28269/200000)⟩, ⟨579, true, (146693/1000000)⟩, ⟨479, true, (52781/250000)⟩, ⟨367, true, (60861/500000)⟩, ⟨378, true, (203847/1000000)⟩, ⟨369, false, (140601/250000)⟩, ⟨346, true, (23853/250000)⟩, ⟨179, true, (95127/1000000)⟩, ⟨135, false, (718589/1000000)⟩, ⟨13, true, (70259/500000)⟩, ⟨123, true, (111783/1000000)⟩, ⟨679, true, (25611/250000)⟩, ⟨357, true, (57829/500000)⟩, ⟨147, true, (31781/200000)⟩, ⟨149, true, (108013/1000000)⟩, ⟨129, true, (49527/500000)⟩, ⟨234, true, (111783/1000000)⟩, ⟨349, false, (2600931593/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 22, 23, 24, 25, 27, 31, 60, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [30, 13], ⟨249, true, (351147/500000)⟩⟩, ⟨.polynomial 0, [31, 14], ⟨349, true, (351147/500000)⟩⟩, ⟨.polynomial 51, [39, 4, 32], ⟨247, true, (65469/200000)⟩⟩, ⟨.polynomial 61, [11, 37, 34], ⟨345, true, (70353/250000)⟩⟩, ⟨.polynomial 52, [12, 9, 34], ⟨347, true, (155067/500000)⟩⟩, ⟨.polynomial 53, [19, 38, 8], ⟨359, true, (355351/1000000)⟩⟩, ⟨.polynomial 54, [12, 39, 30], ⟨389, true, (389847/1000000)⟩⟩, ⟨.polynomial 10, [3, 0, 42, 1, 26], ⟨358, true, (86447/500000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (86447/500000)⟩, ⟨389, true, (389847/1000000)⟩, ⟨359, true, (355351/1000000)⟩, ⟨347, true, (155067/500000)⟩, ⟨345, true, (70353/250000)⟩, ⟨247, true, (65469/200000)⟩, ⟨349, true, (351147/500000)⟩, ⟨249, true, (351147/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 55, [44, 38, 16, 23, 9], ⟨146, true, (76409/500000)⟩⟩, ⟨.polynomial 56, [17, 13, 7, 39, 10], ⟨469, true, (3277/20000)⟩⟩, ⟨.polynomial 15, [21, 26, 50, 46, 33], ⟨139, true, (105871/1000000)⟩⟩, ⟨.polynomial 57, [47, 38, 0, 43, 21], ⟨149, true, (54007/500000)⟩⟩, ⟨.polynomial 24, [3, 45, 38, 10, 42, 1, 19], ⟨147, true, (158909/1000000)⟩⟩, ⟨.polynomial 30, [1, 15, 30, 43, 12, 39, 35], ⟨679, true, (20489/200000)⟩⟩, ⟨.polynomial 32, [32, 23, 52, 47, 26, 18, 34], ⟨279, true, (56347/500000)⟩⟩, ⟨.polynomial 34, [56, 15, 2], ⟨14, true, (392129/1000000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (392129/1000000)⟩, ⟨279, true, (56347/500000)⟩, ⟨679, true, (20489/200000)⟩, ⟨147, true, (158909/1000000)⟩, ⟨149, true, (54007/500000)⟩, ⟨139, true, (105871/1000000)⟩, ⟨469, true, (3277/20000)⟩, ⟨146, true, (76409/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 59, [18, 1, 2], ⟨269, true, (89121/250000)⟩⟩, ⟨.polynomial 66, [46, 7, 42], ⟨489, true, (6997/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [39, 8, 1, 55, 36, 16], ⟨346, true, (95413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [40, 9, 2, 56, 58, 54, 12], ⟨368, true, (7781/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, false⟩, [21, 50, 25, 1, 56, 7], ⟨146, true, (152819/1000000)⟩⟩]
def state62 : List Endpoint := [⟨146, true, (152819/1000000)⟩, ⟨368, true, (7781/62500)⟩, ⟨346, true, (95413/1000000)⟩, ⟨489, true, (6997/20000)⟩, ⟨269, true, (89121/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-392129/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-351147/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-86447/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-389847/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-351147/500000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-6997/20000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-7781/62500),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-155067/500000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-152819/1000000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-158909/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-56347/500000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation18
def factor18 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor19 : Polynomial := [((179647/250000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor20 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-65469/200000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
def factor28 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (392129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((392129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (351147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((351147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨358, true, (86447/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((86447/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (389847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((389847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (351147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((351147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (6997/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((6997/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (7781/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((7781/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (155067/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((155067/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (152819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((152819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (158909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((158909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (56347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((56347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation18.terms (by simpa [CoordinateRelation18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨345, true, (70353/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((70353/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (65469/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((65469/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((128677/1000000),(11321/25000)), ((31859/250000),(524879/1000000)), ((129831/200000),(199989/250000)), ((129831/200000),(391479/500000)), ((129831/200000),(391479/500000)), ((129831/200000),(429227/500000)), ((708533/1000000),(216507/250000)), ((190223/500000),(675371/1000000)), ((77019/250000),(550617/1000000)), ((2899/8000),(689913/1000000)), ((398737/500000),1), ((128677/1000000),(55047/125000)), ((31859/250000),(114641/500000)), ((796151/1000000),1)]

def box0 : Box := [((31/251),(242183/500000)), ((31/251),(31657/55000)), ((26747/50000),(220/251)), ((288301/500000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313653/500000),(220/251)), ((283069/1000000),(734563/1000000)), ((43301/200000),(629483/1000000)), ((305583/1000000),(147067/200000)), ((710677/1000000),1), ((31/251),(260199/500000)), ((31/251),(132139/500000)), ((72111/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(242183/500000)⟩, ⟨1,12,false,(449151/1000000)⟩, ⟨1,13,true,(72111/100000)⟩, ⟨2,10,true,(28263/40000)⟩, ⟨3,10,true,(353917/500000)⟩, ⟨4,10,true,(710677/1000000)⟩, ⟨5,3,true,(288301/500000)⟩, ⟨5,12,false,(132139/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(242183/500000)), ((31/251),(31657/55000)), ((26747/50000),(220/251)), ((288301/500000),(220/251)), ((26747/50000),(220/251)), ((26747/50000),(220/251)), ((313653/500000),(220/251)), ((144697/500000),(180919/250000)), ((236199/1000000),(25051/40000)), ((314603/1000000),(358793/500000)), ((719953/1000000),1), ((31/251),(129529/250000)), ((31/251),(132139/500000)), ((72111/100000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(129529/250000)⟩, ⟨7,10,true,(719953/1000000)⟩, ⟨8,8,false,(25051/40000)⟩, ⟨9,7,false,(180919/250000)⟩, ⟨10,9,false,(358793/500000)⟩, ⟨11,9,true,(314603/1000000)⟩, ⟨12,7,true,(144697/500000)⟩, ⟨13,8,true,(236199/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(242183/500000)), ((31/251),(31657/55000)), ((288301/500000),(220/251)), ((288301/500000),(220/251)), ((288301/500000),(822849/1000000)), ((288301/500000),(220/251)), ((31397/50000),(220/251)), ((144697/500000),(180919/250000)), ((63621/250000),(25051/40000)), ((314603/1000000),(358793/500000)), ((93687/125000),1), ((31/251),(129529/250000)), ((31/251),(132139/500000)), ((72111/100000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(31397/50000)⟩, ⟨15,8,true,(63621/250000)⟩, ⟨16,5,true,(288301/500000)⟩, ⟨17,4,true,(288301/500000)⟩, ⟨18,2,true,(288301/500000)⟩, ⟨2,10,true,(742367/1000000)⟩, ⟨3,10,true,(93687/125000)⟩, ⟨19,4,false,(822849/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(242183/500000)), ((31/251),(31657/55000)), ((288301/500000),(220/251)), ((615533/1000000),(220/251)), ((288301/500000),(822849/1000000)), ((288301/500000),(867019/1000000)), ((31397/50000),(220/251)), ((144697/500000),(180919/250000)), ((63621/250000),(311887/500000)), ((314603/1000000),(358793/500000)), ((189349/250000),1), ((31/251),(502257/1000000)), ((31/251),(32301/125000)), ((376587/500000),1)]
def cutGroup3 : List Cut := [⟨5,3,true,(615533/1000000)⟩, ⟨5,12,false,(32301/125000)⟩, ⟨6,11,false,(256323/500000)⟩, ⟨20,5,false,(867019/1000000)⟩, ⟨20,13,true,(376587/500000)⟩, ⟨7,10,true,(189349/250000)⟩, ⟨21,11,false,(502257/1000000)⟩, ⟨8,8,false,(311887/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(242183/500000)), ((31/251),(31657/55000)), ((288301/500000),(220/251)), ((615533/1000000),(867019/1000000)), ((288301/500000),(822849/1000000)), ((288301/500000),(867019/1000000)), ((334801/500000),(220/251)), ((147529/500000),(144501/200000)), ((270537/1000000),(152109/250000)), ((170859/500000),(714021/1000000)), ((189349/250000),1), ((31/251),(502257/1000000)), ((31/251),(32301/125000)), ((376587/500000),1)]
def cutGroup4 : List Cut := [⟨9,7,false,(144501/200000)⟩, ⟨10,9,false,(714021/1000000)⟩, ⟨11,9,true,(170859/500000)⟩, ⟨12,7,true,(147529/500000)⟩, ⟨14,6,true,(334801/500000)⟩, ⟨15,8,true,(270537/1000000)⟩, ⟨22,8,false,(152109/250000)⟩, ⟨16,3,false,(867019/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(242183/500000)), ((125081/1000000),(547913/1000000)), ((288301/500000),(212167/250000)), ((615533/1000000),(822849/1000000)), ((615533/1000000),(822849/1000000)), ((615533/1000000),(867019/1000000)), ((334801/500000),(220/251)), ((147529/500000),(144501/200000)), ((270537/1000000),(152109/250000)), ((170859/500000),(714021/1000000)), ((189349/250000),1), ((31/251),(502257/1000000)), ((125081/1000000),(32301/125000)), ((376587/500000),1)]
def cutGroup5 : List Cut := [⟨16,5,true,(615533/1000000)⟩, ⟨23,2,false,(874919/1000000)⟩, ⟨24,12,true,(125081/1000000)⟩, ⟨25,1,true,(125081/1000000)⟩, ⟨17,3,false,(822849/1000000)⟩, ⟨17,4,true,(615533/1000000)⟩, ⟨26,1,false,(547913/1000000)⟩, ⟨27,2,false,(212167/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64263/500000),(47489/100000)), ((31483/250000),(547913/1000000)), ((615533/1000000),(212167/250000)), ((615533/1000000),(822849/1000000)), ((615533/1000000),(822849/1000000)), ((615533/1000000),(867019/1000000)), ((334801/500000),(220/251)), ((147529/500000),(144501/200000)), ((270537/1000000),(152109/250000)), ((170859/500000),(714021/1000000)), ((788677/1000000),1), ((128677/1000000),(502257/1000000)), ((31483/250000),(32301/125000)), ((196349/250000),1)]
def cutGroup6 : List Cut := [⟨18,2,true,(615533/1000000)⟩, ⟨28,0,true,(64263/500000)⟩, ⟨29,1,true,(31483/250000)⟩, ⟨0,0,false,(47489/100000)⟩, ⟨30,12,true,(31483/250000)⟩, ⟨31,11,true,(128677/1000000)⟩, ⟨1,13,true,(196349/250000)⟩, ⟨2,10,true,(788677/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((64263/500000),(47489/100000)), ((31483/250000),(547913/1000000)), ((615533/1000000),(212167/250000)), ((129831/200000),(822849/1000000)), ((615533/1000000),(391479/500000)), ((615533/1000000),(429227/500000)), ((334801/500000),(216507/250000)), ((147529/500000),(144501/200000)), ((270537/1000000),(152109/250000)), ((170859/500000),(714021/1000000)), ((398737/500000),1), ((128677/1000000),(29089/62500)), ((31483/250000),(114641/500000)), ((796151/1000000),1)]
def cutGroup7 : List Cut := [⟨19,4,false,(391479/500000)⟩, ⟨5,3,true,(129831/200000)⟩, ⟨5,12,false,(114641/500000)⟩, ⟨6,11,false,(29089/62500)⟩, ⟨20,5,false,(429227/500000)⟩, ⟨20,13,true,(796151/1000000)⟩, ⟨7,10,true,(398737/500000)⟩, ⟨32,6,false,(216507/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((64263/500000),(47489/100000)), ((31483/250000),(547913/1000000)), ((615533/1000000),(212167/250000)), ((129831/200000),(822849/1000000)), ((615533/1000000),(391479/500000)), ((615533/1000000),(429227/500000)), ((708533/1000000),(216507/250000)), ((190223/500000),(675371/1000000)), ((270537/1000000),(598083/1000000)), ((2899/8000),(689913/1000000)), ((398737/500000),1), ((128677/1000000),(55047/125000)), ((31483/250000),(114641/500000)), ((796151/1000000),1)]
def cutGroup8 : List Cut := [⟨21,8,false,(598083/1000000)⟩, ⟨21,11,false,(55047/125000)⟩, ⟨33,7,false,(675371/1000000)⟩, ⟨34,9,false,(5551/8000)⟩, ⟨10,9,false,(689913/1000000)⟩, ⟨11,9,true,(2899/8000)⟩, ⟨12,7,true,(190223/500000)⟩, ⟨14,6,true,(708533/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128677/1000000),(11321/25000)), ((31859/250000),(547913/1000000)), ((615533/1000000),(212167/250000)), ((129831/200000),(391479/500000)), ((615533/1000000),(391479/500000)), ((129831/200000),(429227/500000)), ((708533/1000000),(216507/250000)), ((190223/500000),(675371/1000000)), ((77019/250000),(550617/1000000)), ((2899/8000),(689913/1000000)), ((398737/500000),1), ((128677/1000000),(55047/125000)), ((31859/250000),(114641/500000)), ((796151/1000000),1)]
def cutGroup9 : List Cut := [⟨15,8,true,(77019/250000)⟩, ⟨22,8,false,(550617/1000000)⟩, ⟨16,5,true,(129831/200000)⟩, ⟨35,0,true,(128677/1000000)⟩, ⟨24,0,false,(11321/25000)⟩, ⟨24,12,true,(31859/250000)⟩, ⟨25,1,true,(31859/250000)⟩, ⟨17,3,false,(391479/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,4,true,(129831/200000)⟩, ⟨26,1,false,(524879/1000000)⟩, ⟨27,2,false,(199989/250000)⟩, ⟨18,2,true,(129831/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) false, Bracket.fact (6,1,8) true, Bracket.fact (5,8,6) false, Bracket.fact (8,9,6) false, Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-63652251509/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-671411163/10000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-192224820021/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1028186161/20000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((7568784949/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-79727007101/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4087625063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((17586228411/250000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-16167188251/62500000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-28223132097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-49269/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-31421910151/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((198861857/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-7623384989/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-20227204693/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((106777500511/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((72574690793/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,8,6) false) := by
    apply Bracket.fact_intro (5,8,6) false
    change sarea (W 5) (W 8) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 8 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,8,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,8,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (4,5,8)) (sg := true) (ps := [6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
          [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((273507865537/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,8,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,1,8) true) :=
    Plucker.infer_sound (p := ⟨6,0,1,8,9⟩) ht19
      (by decide : Plucker.infer ⟨6,0,1,8,9⟩ tb19 = some (Bracket.fact (6,1,8) true))
  let tb20 := (Bracket.fact (6,1,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) false) := by
    apply Bracket.fact_intro (1,8,7) false
    change sarea (W 1) (W 8) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (4,1,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
          [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((41848181431/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (76926898783/125000000000)⟩, ⟨389, false, (72574690793/125000000000)⟩, ⟨139, false, (42950011953/100000000000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨359, false, (329493512651/500000000000)⟩, ⟨358, false, (70169/200000)⟩, ⟨349, false, (379664532401/500000000000)⟩, ⟨134, false, (20236134853/25000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨247, false, (497539797747/1000000000000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨245, false, (106777500511/200000000000)⟩, ⟨235, false, (16813/25000)⟩, ⟨18, false, (729777/1000000)⟩, ⟨58, false, (871323/1000000)⟩, ⟨15, false, (285692370183/500000000000)⟩, ⟨14, false, (729777/1000000)⟩, ⟨45, false, (53345210391/100000000000)⟩, ⟨38, false, (5559361651/12500000000)⟩, ⟨34, false, (89614984351/125000000000)⟩, ⟨25, false, (16043687359/25000000000)⟩, ⟨24, false, (313056002861/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (219139256883/1000000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (14716207247/125000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (4763865147/25000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (419873/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (56114034089/200000000000)⟩, ⟨13, true, (5097554553/40000000000)⟩, ⟨35, true, (129831/200000)⟩, ⟨34, true, (46654789609/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (76926898783/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((76926898783/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (72574690793/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((72574690793/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (42950011953/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((42950011953/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (58705657591/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((58705657591/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (329493512651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((329493512651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (70169/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((70169/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (379664532401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((379664532401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (20236134853/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((20236134853/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (70169/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((70169/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218141/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218141/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (497539797747/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((497539797747/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (26526034117/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((26526034117/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (106777500511/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((106777500511/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (16813/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((16813/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (729777/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((729777/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (871323/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((871323/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (285692370183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((285692370183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (729777/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((729777/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (53345210391/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((53345210391/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (5559361651/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((5559361651/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (89614984351/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((89614984351/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16043687359/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16043687359/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (313056002861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((313056002861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (219139256883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-219139256883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (14716207247/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-14716207247/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (4763865147/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4763865147/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (419873/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-419873/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (129831/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-129831/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (56114034089/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-56114034089/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (5097554553/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-5097554553/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (129831/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-129831/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (46654789609/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-46654789609/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(1,[345, 369]), (-1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,2,3,6⟩
def clause : Clause := [[(1,[24, 346]), (-1,[34, 246]), (-1,[46, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(-1,[35, 568]), (1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (-1,[357, 568]), (1,[358, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (-1,[356, 467]), (1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (-1,[356, 468]), (1,[368, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (-1,[367, 568]), (1,[368, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(-1,[356, 689]), (1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (-1,[137, 478]), (1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(-1,[178, 349]), (1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 9 0 4 7 8
def clause : Clause := [[(-1,[47, 389]), (-1,[478, 39]), (1,[78, 349]), (-1,[48, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 9 0 1 7 8
def clause : Clause := [[(1,[17, 389]), (-1,[178, 39]), (-1,[78, 139]), (-1,[18, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(1,[147, 389]), (-1,[178, 349]), (-1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(-1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 8 3 4 7 9
def clause : Clause := [[(-1,[347, 189]), (1,[479, 138]), (-1,[379, 148]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 3 5 1 9
def clause : Clause := [[(-1,[135, 689]), (-1,[159, 368]), (-1,[139, 568]), (1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (-1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportQuad (3,5,4,8) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [((-2697/5000),[]), (1,[(3,8,5)]), (1,[(3,5,9)]), (-1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,4,1)]), (1,[(4,6,7)]), (1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,3,7,9⟩
def clause : Clause := [[(-1,[234, 479]), (-1,[247, 349]), (1,[249, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,3,6,7,9⟩
def clause : Clause := [[(-1,[346, 479]), (1,[347, 469]), (-1,[349, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,5,6,7,9⟩
def clause : Clause := [[(-1,[156, 179]), (1,[157, 169]), (-1,[159, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(1,[146, 679]), (-1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,1,7,8,9⟩
def clause : Clause := [[(-1,[167, 689]), (1,[168, 679]), (-1,[169, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (-1,[137, 467]), (1,[367, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(1,[147, 789]), (-1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (-1,[379, 489]), (1,[389, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (-1,[469, 179]), (1,[479, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨9,4,6,7,8⟩
def clause : Clause := [[(-1,[469, 789]), (-1,[479, 689]), (1,[489, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (-1,[179, 689]), (1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(-1,[178, 249]), (1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 8 2 4 1 6
def clause : Clause := [[(1,[124, 368]), (-1,[146, 238]), (-1,[126, 348]), (-1,[246, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (-1,[467, 139]), (1,[147, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 9 3 1 6 7
def clause : Clause := [[(1,[136, 479]), (-1,[167, 349]), (-1,[367, 149]), (-1,[137, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 4 9 3 1 7 8
def clause : Clause := [[(-1,[137, 489]), (-1,[178, 349]), (-1,[378, 149]), (1,[138, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 1 6 2 3 4 7
def clause : Clause := [[(-1,[234, 167]), (1,[347, 126]), (-1,[247, 136]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 1 6 2 3 7 9
def clause : Clause := [[(-1,[237, 169]), (-1,[379, 126]), (1,[279, 136]), (-1,[239, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 8 2 4 7 9
def clause : Clause := [[(-1,[247, 189]), (1,[479, 128]), (-1,[279, 148]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (-1,[467, 138]), (1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 8 4 6 7 9
def clause : Clause := [[(-1,[467, 189]), (1,[679, 148]), (-1,[479, 168]), (-1,[469, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(1,[234]), (-1,[248]), (-1,[238]), (1,[348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,4,1,8)
def clause : Clause := [[(1,[124]), (-1,[128]), (1,[248]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 3) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (3,5,4,8) [6] false 0 (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by
      have hSpread := p.quad_spread (i := 6) (j := 2) (k := 3) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 9) (b := 3)
          (c := 8) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 9) (b := 3) (c := 8) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 9) (b := 3) (c := 8) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (3,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (3,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (9,8,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (9,8,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by simpa [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 2) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,3)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 3) (W 4) (W 1) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 1) < 0 := Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 35], ⟨679, false, (3987/25000)⟩⟩, ⟨.polynomial 1, [70, 68, 41], ⟨45, true, (303729/1000000)⟩⟩, ⟨.polynomial 2, [14, 61, 43], ⟨256, false, (21743/62500)⟩⟩, ⟨.polynomial 3, [11, 51, 44], ⟨346, false, (32969/200000)⟩⟩, ⟨.polynomial 3, [12, 57, 52], ⟨456, false, (32969/200000)⟩⟩, ⟨.polynomial 4, [11, 57, 49], ⟨479, false, (38733/100000)⟩⟩, ⟨.polynomial 5, [11, 54, 36], ⟨368, false, (32969/200000)⟩⟩, ⟨.polynomial 6, [39, 37, 34], ⟨158, true, (405139/1000000)⟩⟩]
def state0 : List Endpoint := [⟨158, true, (405139/1000000)⟩, ⟨368, false, (32969/200000)⟩, ⟨479, false, (38733/100000)⟩, ⟨456, false, (32969/200000)⟩, ⟨346, false, (32969/200000)⟩, ⟨256, false, (21743/62500)⟩, ⟨45, true, (303729/1000000)⟩, ⟨679, false, (3987/25000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [85, 59, 83, 69, 27], ⟨234, true, (23401/200000)⟩⟩, ⟨.polynomial 8, [86, 59, 81, 0, 29], ⟨239, true, (135817/1000000)⟩⟩, ⟨.polynomial 9, [87, 57, 84, 71, 23], ⟨38, true, (2567/20000)⟩⟩, ⟨.polynomial 9, [88, 58, 85, 72, 30], ⟨235, true, (194083/1000000)⟩⟩, ⟨.polynomial 10, [73, 62, 2, 63, 13], ⟨234, true, (132919/1000000)⟩⟩, ⟨.polynomial 11, [66, 59, 63, 61, 21], ⟨369, true, (295259/1000000)⟩⟩, ⟨.polynomial 12, [68, 58, 66, 59, 20], ⟨137, true, (119169/1000000)⟩⟩, ⟨.polynomial 13, [90, 74, 85, 2, 11], ⟨24, true, (338199/1000000)⟩⟩]
def state1 : List Endpoint := [⟨24, true, (338199/1000000)⟩, ⟨137, true, (119169/1000000)⟩, ⟨369, true, (295259/1000000)⟩, ⟨234, true, (132919/1000000)⟩, ⟨235, true, (194083/1000000)⟩, ⟨38, true, (2567/20000)⟩, ⟨239, true, (135817/1000000)⟩, ⟨234, true, (23401/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [87, 75, 86, 76, 38], ⟨146, true, (5781/40000)⟩⟩, ⟨.polynomial 15, [4, 0, 76, 71, 28], ⟨346, true, (98667/1000000)⟩⟩, ⟨.polynomial 16, [78, 53, 77, 56, 28], ⟨146, true, (29421/200000)⟩⟩, ⟨.polynomial 17, [77, 55, 76, 57, 30], ⟨479, true, (106603/1000000)⟩⟩, ⟨.polynomial 18, [79, 0, 77, 55, 30], ⟨469, true, (9353/62500)⟩⟩, ⟨.polynomial 19, [28, 15, 73, 57, 71], ⟨147, false, (207187/500000)⟩⟩, ⟨.polynomial 20, [96, 78, 89, 10, 43], ⟨357, true, (122199/1000000)⟩⟩, ⟨.polynomial 21, [97, 53, 89, 71, 28], ⟨56, true, (71207/200000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (71207/200000)⟩, ⟨357, true, (122199/1000000)⟩, ⟨147, false, (207187/500000)⟩, ⟨469, true, (9353/62500)⟩, ⟨479, true, (106603/1000000)⟩, ⟨146, true, (29421/200000)⟩, ⟨346, true, (98667/1000000)⟩, ⟨146, true, (5781/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [73, 54, 72, 16, 29], ⟨156, true, (139733/500000)⟩⟩, ⟨.polynomial 23, [73, 54, 2, 55, 30], ⟨567, true, (106347/1000000)⟩⟩, ⟨.polynomial 24, [102, 62, 90, 86, 43], ⟨129, true, (25073/250000)⟩⟩, ⟨.polynomial 25, [100, 58, 91, 76, 43], ⟨139, true, (79/625)⟩⟩, ⟨.polynomial 26, [93, 59, 92, 20, 44], ⟨189, true, (13919/125000)⟩⟩, ⟨.polynomial 27, [83, 55, 14, 66, 32], ⟨147, true, (166577/1000000)⟩⟩, ⟨.polynomial 28, [12, 4, 78, 65, 25], ⟨367, true, (2903/25000)⟩⟩, ⟨.polynomial 29, [13, 61, 79, 65, 26], ⟨368, true, (27033/250000)⟩⟩]
def state3 : List Endpoint := [⟨368, true, (27033/250000)⟩, ⟨367, true, (2903/25000)⟩, ⟨147, true, (166577/1000000)⟩, ⟨189, true, (13919/125000)⟩, ⟨139, true, (79/625)⟩, ⟨129, true, (25073/250000)⟩, ⟨567, true, (106347/1000000)⟩, ⟨156, true, (139733/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [14, 62, 80, 66, 25], ⟨456, true, (27033/250000)⟩⟩, ⟨.polynomial 30, [81, 57, 2, 63, 26], ⟨567, true, (58989/500000)⟩⟩, ⟨.polynomial 31, [82, 57, 20, 64, 27], ⟨569, true, (109521/500000)⟩⟩, ⟨.polynomial 32, [87, 61, 20, 68, 13], ⟨378, true, (71427/500000)⟩⟩, ⟨.polynomial 33, [108, 67, 100, 82, 38], ⟨59, true, (151667/1000000)⟩⟩, ⟨.polynomial 34, [87, 68, 9, 76, 41], ⟨149, true, (115779/1000000)⟩⟩, ⟨.polynomial 35, [63, 25, 82, 98, 10, 96, 47], ⟨137, true, (128551/1000000)⟩⟩, ⟨.polynomial 36, [65, 89, 10, 91, 64, 90, 46], ⟨789, true, (64401/500000)⟩⟩]
def state4 : List Endpoint := [⟨789, true, (64401/500000)⟩, ⟨137, true, (128551/1000000)⟩, ⟨149, true, (115779/1000000)⟩, ⟨59, true, (151667/1000000)⟩, ⟨378, true, (71427/500000)⟩, ⟨569, true, (109521/500000)⟩, ⟨567, true, (58989/500000)⟩, ⟨456, true, (27033/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨789, true, (64401/500000)⟩, ⟨137, true, (128551/1000000)⟩, ⟨149, true, (115779/1000000)⟩, ⟨59, true, (151667/1000000)⟩, ⟨378, true, (71427/500000)⟩, ⟨569, true, (109521/500000)⟩, ⟨567, true, (58989/500000)⟩, ⟨456, true, (27033/250000)⟩, ⟨368, true, (27033/250000)⟩, ⟨147, true, (166577/1000000)⟩, ⟨189, true, (13919/125000)⟩, ⟨139, true, (79/625)⟩, ⟨129, true, (25073/250000)⟩, ⟨156, true, (139733/500000)⟩, ⟨56, true, (71207/200000)⟩, ⟨357, true, (122199/1000000)⟩, ⟨469, true, (9353/62500)⟩, ⟨146, true, (29421/200000)⟩, ⟨346, true, (98667/1000000)⟩, ⟨24, true, (338199/1000000)⟩, ⟨234, true, (132919/1000000)⟩, ⟨235, true, (194083/1000000)⟩, ⟨38, true, (2567/20000)⟩, ⟨239, true, (135817/1000000)⟩, ⟨158, true, (405139/1000000)⟩, ⟨368, false, (32969/200000)⟩, ⟨346, false, (32969/200000)⟩, ⟨256, false, (21743/62500)⟩, ⟨45, true, (303729/1000000)⟩, ⟨679, false, (3987/25000)⟩, ⟨589, false, (76926898783/125000000000)⟩, ⟨389, false, (72574690793/125000000000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨359, false, (329493512651/500000000000)⟩, ⟨358, false, (70169/200000)⟩, ⟨349, false, (379664532401/500000000000)⟩, ⟨134, false, (20236134853/25000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨245, false, (106777500511/200000000000)⟩, ⟨18, false, (729777/1000000)⟩, ⟨58, false, (871323/1000000)⟩, ⟨15, false, (285692370183/500000000000)⟩, ⟨45, false, (53345210391/100000000000)⟩, ⟨38, false, (5559361651/12500000000)⟩, ⟨24, false, (313056002861/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨145, true, (4763865147/25000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (56114034089/200000000000)⟩, ⟨35, true, (129831/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 24, 27, 28, 29, 30, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 58, 59, 62, 63, 64, 66, 68, 70, 71, 73, 74, 75, 77, 82, 83, 84, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [19, 61, 70, 82, 80, 21, 37], ⟨26, true, (19573/62500)⟩⟩, ⟨.polynomial 38, [72, 62, 18, 22, 71, 63, 38], ⟨126, true, (109353/250000)⟩⟩, ⟨.polynomial 39, [72, 17, 57, 23, 71, 63, 39], ⟨267, true, (157793/1000000)⟩⟩, ⟨.polynomial 40, [82, 61, 56, 84, 81, 62, 38], ⟨78, true, (171431/1000000)⟩⟩, ⟨.polynomial 41, [53, 85, 0, 15, 80, 63, 35], ⟨17, true, (126953/1000000)⟩⟩, ⟨.polynomial 42, [76, 64, 14, 28, 74, 16, 40], ⟨127, true, (40309/250000)⟩⟩, ⟨.polynomial 43, [55, 69, 59, 17, 62, 65, 37], ⟨147, true, (43319/200000)⟩⟩, ⟨.polynomial 44, [80, 9, 66, 78, 30, 0, 43], ⟨279, true, (6469/50000)⟩⟩]
def state5 : List Endpoint := [⟨279, true, (6469/50000)⟩, ⟨147, true, (43319/200000)⟩, ⟨127, true, (40309/250000)⟩, ⟨17, true, (126953/1000000)⟩, ⟨78, true, (171431/1000000)⟩, ⟨267, true, (157793/1000000)⟩, ⟨126, true, (109353/250000)⟩, ⟨26, true, (19573/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [56, 10, 8, 25, 55, 1, 37], ⟨148, true, (312629/1000000)⟩⟩, ⟨.polynomial 46, [92, 63, 81, 89, 31, 79, 35], ⟨28, true, (35469/200000)⟩⟩, ⟨.polynomial 47, [93, 61, 82, 24, 0, 71, 37], ⟨38, true, (20931/125000)⟩⟩, ⟨.polynomial 48, [31, 16, 79, 72, 34, 18, 46], ⟨256, true, (71341/500000)⟩⟩, ⟨.polynomial 49, [40, 61, 89, 3, 91, 36, 53], ⟨457, true, (5207/40000)⟩⟩, ⟨.polynomial 50, [77, 23, 72, 4, 76, 62, 45], ⟨479, true, (212387/1000000)⟩⟩, ⟨.polynomial 51, [96, 62, 74, 88, 3, 20, 56], ⟨367, true, (60869/500000)⟩⟩, ⟨.polynomial 52, [67, 89, 90, 21, 18, 65, 44], ⟨15, true, (105737/500000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (105737/500000)⟩, ⟨367, true, (60869/500000)⟩, ⟨479, true, (212387/1000000)⟩, ⟨457, true, (5207/40000)⟩, ⟨256, true, (71341/500000)⟩, ⟨38, true, (20931/125000)⟩, ⟨28, true, (35469/200000)⟩, ⟨148, true, (312629/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [82, 66, 73, 1, 78, 71, 52], ⟨567, true, (135297/1000000)⟩⟩, ⟨.polynomial 54, [19, 2, 28, 72, 80, 67, 53], ⟨679, true, (111671/1000000)⟩⟩, ⟨.polynomial 55, [80, 65, 70, 26, 29, 69, 51], ⟨168, true, (12471/100000)⟩⟩, ⟨.polynomial 56, [21, 23, 30, 72, 82, 68, 55], ⟨789, true, (17967/125000)⟩⟩, ⟨.polynomial 57, [99, 15, 13], ⟨14, true, (109137/250000)⟩⟩, ⟨.polynomial 58, [91, 18, 76], ⟨247, true, (343793/1000000)⟩⟩, ⟨.polynomial 59, [40, 83, 29], ⟨345, true, (299799/1000000)⟩⟩, ⟨.polynomial 60, [58, 82, 9], ⟨347, false, (453943/1000000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (453943/1000000)⟩, ⟨345, true, (299799/1000000)⟩, ⟨247, true, (343793/1000000)⟩, ⟨14, true, (109137/250000)⟩, ⟨789, true, (17967/125000)⟩, ⟨168, true, (12471/100000)⟩, ⟨679, true, (111671/1000000)⟩, ⟨567, true, (135297/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨347, false, (453943/1000000)⟩, ⟨345, true, (299799/1000000)⟩, ⟨247, true, (343793/1000000)⟩, ⟨14, true, (109137/250000)⟩, ⟨789, true, (17967/125000)⟩, ⟨168, true, (12471/100000)⟩, ⟨679, true, (111671/1000000)⟩, ⟨567, true, (135297/1000000)⟩, ⟨15, true, (105737/500000)⟩, ⟨367, true, (60869/500000)⟩, ⟨457, true, (5207/40000)⟩, ⟨256, true, (71341/500000)⟩, ⟨279, true, (6469/50000)⟩, ⟨147, true, (43319/200000)⟩, ⟨127, true, (40309/250000)⟩, ⟨126, true, (109353/250000)⟩, ⟨26, true, (19573/62500)⟩, ⟨137, true, (128551/1000000)⟩, ⟨149, true, (115779/1000000)⟩, ⟨378, true, (71427/500000)⟩, ⟨569, true, (109521/500000)⟩, ⟨456, true, (27033/250000)⟩, ⟨368, true, (27033/250000)⟩, ⟨139, true, (79/625)⟩, ⟨129, true, (25073/250000)⟩, ⟨156, true, (139733/500000)⟩, ⟨469, true, (9353/62500)⟩, ⟨234, true, (132919/1000000)⟩, ⟨235, true, (194083/1000000)⟩, ⟨368, false, (32969/200000)⟩, ⟨679, false, (3987/25000)⟩, ⟨589, false, (76926898783/125000000000)⟩, ⟨389, false, (72574690793/125000000000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨358, false, (70169/200000)⟩, ⟨349, false, (379664532401/500000000000)⟩, ⟨134, false, (20236134853/25000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨245, false, (106777500511/200000000000)⟩, ⟨15, false, (285692370183/500000000000)⟩, ⟨45, false, (53345210391/100000000000)⟩, ⟨38, false, (5559361651/12500000000)⟩, ⟨24, false, (313056002861/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (4763865147/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨349, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (56114034089/200000000000)⟩, ⟨35, true, (129831/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 22, 23, 25, 26, 28, 29, 31, 32, 35, 36, 37, 40, 44, 45, 49, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 83, 85, 86, 87, 89, 91, 92, 94, 95, 96, 99, 101, 103, 104, 105, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [55, 22, 48], ⟨358, true, (73533/250000)⟩⟩, ⟨.polynomial 62, [10, 55, 7], ⟨369, true, (326409/1000000)⟩⟩, ⟨.polynomial 63, [21, 56, 6], ⟨389, true, (37959/100000)⟩⟩, ⟨.polynomial 64, [54, 29, 48], ⟨489, true, (10489/31250)⟩⟩, ⟨.polynomial 65, [29, 52, 9], ⟨158, true, (62147/125000)⟩⟩, ⟨.polynomial 66, [12, 53, 51], ⟨578, true, (321297/1000000)⟩⟩, ⟨.polynomial 67, [54, 26, 51], ⟨589, true, (202521/500000)⟩⟩, ⟨.polynomial 68, [6, 44], ⟨348, true, (51409/500000)⟩⟩]
def state8 : List Endpoint := [⟨348, true, (51409/500000)⟩, ⟨589, true, (202521/500000)⟩, ⟨578, true, (321297/1000000)⟩, ⟨158, true, (62147/125000)⟩, ⟨489, true, (10489/31250)⟩, ⟨389, true, (37959/100000)⟩, ⟨369, true, (326409/1000000)⟩, ⟨358, true, (73533/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [42, 17, 15], ⟨359, true, (44559/100000)⟩⟩, ⟨.polynomial 70, [3, 43], ⟨357, true, (42221/200000)⟩⟩, ⟨.polynomial 71, [37], ⟨123, true, (132919/1000000)⟩⟩, ⟨.polynomial 72, [19], ⟨13, true, (105737/500000)⟩⟩, ⟨.polynomial 73, [70], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 74, [14], ⟨135, false, (700201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [58, 75, 81, 30, 17, 76], ⟨146, true, (83963/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [57, 25, 80, 81, 85, 42, 43], ⟨237, true, (117581/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (117581/1000000)⟩, ⟨146, true, (83963/500000)⟩, ⟨135, false, (700201/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (105737/500000)⟩, ⟨123, true, (132919/1000000)⟩, ⟨357, true, (42221/200000)⟩, ⟨359, true, (44559/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 26, 81, 82, 80, 34, 65], ⟨179, true, (96971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [57, 38, 28, 78, 80, 9, 16], ⟨368, true, (130659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [57, 3, 33, 79, 45, 76], ⟨346, true, (102331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 32, 33, 21, 46, 77], ⟨347, true, (314999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 33, 34, 22, 80, 38], ⟨479, true, (223979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 0, 33, 23, 84, 13, 18], ⟨378, true, (207373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 43, 77, 3, 6, 24, 81], ⟨267, true, (83527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,7, true⟩, [60, 44, 78, 4, 3, 13], ⟨367, true, (145071/1000000)⟩⟩]
def state10 : List Endpoint := [⟨367, true, (145071/1000000)⟩, ⟨267, true, (83527/500000)⟩, ⟨378, true, (207373/1000000)⟩, ⟨479, true, (223979/1000000)⟩, ⟨347, true, (314999/1000000)⟩, ⟨346, true, (102331/1000000)⟩, ⟨368, true, (130659/1000000)⟩, ⟨179, true, (96971/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [61, 45, 79, 5, 47, 42, 73], ⟨169, true, (27333/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [61, 38, 42, 5, 82, 43], ⟨479, true, (230759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, false⟩, [26, 78, 2, 7, 84, 39], ⟨146, true, (191007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, false⟩, [27, 79, 3, 8, 84, 1], ⟨469, true, (971/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [63, 0, 26, 9, 63], ⟨369, false, (462799/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 3, 83, 9, 18, 91, 53], ⟨127, true, (91461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,1, true⟩, [65, 4, 84, 10, 88, 53], ⟨137, true, (68717/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 5,1, true⟩, [66, 5, 85, 11, 17, 18, 80], ⟨157, false, (322871/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, false, (322871/1000000)⟩, ⟨137, true, (68717/500000)⟩, ⟨127, true, (91461/500000)⟩, ⟨369, false, (462799/1000000)⟩, ⟨469, true, (971/5000)⟩, ⟨146, true, (191007/1000000)⟩, ⟨479, true, (230759/1000000)⟩, ⟨169, true, (27333/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨157, false, (322871/1000000)⟩, ⟨137, true, (68717/500000)⟩, ⟨127, true, (91461/500000)⟩, ⟨369, false, (462799/1000000)⟩, ⟨469, true, (971/5000)⟩, ⟨146, true, (191007/1000000)⟩, ⟨169, true, (27333/250000)⟩, ⟨367, true, (145071/1000000)⟩, ⟨267, true, (83527/500000)⟩, ⟨378, true, (207373/1000000)⟩, ⟨346, true, (102331/1000000)⟩, ⟨368, true, (130659/1000000)⟩, ⟨179, true, (96971/1000000)⟩, ⟨237, true, (117581/1000000)⟩, ⟨135, false, (700201/1000000)⟩, ⟨13, true, (105737/500000)⟩, ⟨357, true, (42221/200000)⟩, ⟨359, true, (44559/100000)⟩, ⟨348, true, (51409/500000)⟩, ⟨589, true, (202521/500000)⟩, ⟨578, true, (321297/1000000)⟩, ⟨158, true, (62147/125000)⟩, ⟨489, true, (10489/31250)⟩, ⟨369, true, (326409/1000000)⟩, ⟨247, true, (343793/1000000)⟩, ⟨789, true, (17967/125000)⟩, ⟨168, true, (12471/100000)⟩, ⟨279, true, (6469/50000)⟩, ⟨147, true, (43319/200000)⟩, ⟨149, true, (115779/1000000)⟩, ⟨139, true, (79/625)⟩, ⟨235, true, (194083/1000000)⟩, ⟨368, false, (32969/200000)⟩, ⟨679, false, (3987/25000)⟩, ⟨589, false, (76926898783/125000000000)⟩, ⟨389, false, (72574690793/125000000000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨358, false, (70169/200000)⟩, ⟨349, false, (379664532401/500000000000)⟩, ⟨134, false, (20236134853/25000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨15, false, (285692370183/500000000000)⟩, ⟨38, false, (5559361651/12500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (4763865147/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨349, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨39, true, (56114034089/200000000000)⟩, ⟨35, true, (129831/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 34, 36, 37, 44, 45, 50, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 93, 95, 96, 100, 101, 102] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,4, true⟩, [37, 48, 11, 55, 40, 18], ⟨346, false, (137591/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [38, 49, 12, 56, 15, 37], ⟨136, false, (96921/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,1, false⟩, [39, 50, 13, 57, 58, 23], ⟨156, true, (151931/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,7, false⟩, [40, 51, 14, 58, 19, 23], ⟨567, true, (70563/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [41, 52, 15, 59, 41], ⟨568, false, (63593/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, false⟩, [42, 53, 16, 60, 22, 24], ⟨569, true, (5637/25000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,9, false⟩, [42, 53, 15, 7, 63, 35, 28], ⟨479, true, (64713/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [43, 54, 16, 8, 63, 28], ⟨157, true, (219229/1000000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (219229/1000000)⟩, ⟨479, true, (64713/250000)⟩, ⟨569, true, (5637/25000)⟩, ⟨568, false, (63593/500000)⟩, ⟨567, true, (70563/500000)⟩, ⟨156, true, (151931/500000)⟩, ⟨136, false, (96921/200000)⟩, ⟨346, false, (137591/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,1), 7, 6,9, false⟩, [44, 55, 17, 9, 31, 14, 53], ⟨679, true, (27149/200000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 3,4, true⟩, [12, 0, 63, 16, 8, 47], ⟨347, false, (411669/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,9), 7, 5,8, false⟩, [13, 1, 64, 17, 47, 5, 44], ⟨578, false, (54963/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [0, 57, 59, 7, 42, 24, 70], ⟨236, true, (59789/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 1,7, false⟩, [46, 57, 6, 60, 4, 59, 24], ⟨167, true, (4507/40000)⟩⟩, ⟨.polynomial 75, [65, 0], ⟨134, true, (28501/40000)⟩⟩, ⟨.polynomial 0, [66, 5], ⟨349, true, (147119/200000)⟩⟩, ⟨.polynomial 76, [57, 73, 20], ⟨126, false, (564827/1000000)⟩⟩]
def state13 : List Endpoint := [⟨126, false, (564827/1000000)⟩, ⟨349, true, (147119/200000)⟩, ⟨134, true, (28501/40000)⟩, ⟨167, true, (4507/40000)⟩, ⟨236, true, (59789/500000)⟩, ⟨578, false, (54963/125000)⟩, ⟨347, false, (411669/1000000)⟩, ⟨679, true, (27149/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [40, 18, 44], ⟨124, true, (74331/100000)⟩⟩, ⟨.polynomial 78, [75, 25, 69], ⟨247, true, (176527/500000)⟩⟩, ⟨.polynomial 79, [0, 45, 11], ⟨249, true, (370643/500000)⟩⟩, ⟨.polynomial 80, [29, 26, 71], ⟨347, true, (170201/500000)⟩⟩, ⟨.polynomial 80, [10, 30, 72], ⟨367, false, (108169/500000)⟩⟩, ⟨.polynomial 4, [59, 75, 14], ⟨347, false, (203739/500000)⟩⟩, ⟨.polynomial 4, [60, 2, 76], ⟨479, false, (40741/125000)⟩⟩, ⟨.polynomial 5, [78, 34, 71], ⟨358, true, (316659/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (316659/1000000)⟩, ⟨479, false, (40741/125000)⟩, ⟨347, false, (203739/500000)⟩, ⟨367, false, (108169/500000)⟩, ⟨347, true, (170201/500000)⟩, ⟨249, true, (370643/500000)⟩, ⟨247, true, (176527/500000)⟩, ⟨124, true, (74331/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [25, 31, 11], ⟨136, true, (19759/50000)⟩⟩, ⟨.polynomial 82, [26, 34, 72], ⟨138, true, (437807/1000000)⟩⟩, ⟨.polynomial 83, [35, 80, 51], ⟨389, true, (444109/1000000)⟩⟩, ⟨.polynomial 84, [78, 31, 72], ⟨489, true, (1901/5000)⟩⟩, ⟨.polynomial 6, [25, 76, 54], ⟨158, true, (130393/250000)⟩⟩, ⟨.polynomial 9, [92, 5, 91, 88, 73], ⟨235, true, (100979/500000)⟩⟩, ⟨.polynomial 85, [93, 3, 91, 89, 74], ⟨239, true, (30307/200000)⟩⟩, ⟨.polynomial 10, [90, 16, 0, 49, 66], ⟨234, true, (72331/500000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (72331/500000)⟩, ⟨239, true, (30307/200000)⟩, ⟨235, true, (100979/500000)⟩, ⟨158, true, (130393/250000)⟩, ⟨489, true, (1901/5000)⟩, ⟨389, true, (444109/1000000)⟩, ⟨138, true, (437807/1000000)⟩, ⟨136, true, (19759/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨234, true, (72331/500000)⟩, ⟨239, true, (30307/200000)⟩, ⟨235, true, (100979/500000)⟩, ⟨158, true, (130393/250000)⟩, ⟨489, true, (1901/5000)⟩, ⟨138, true, (437807/1000000)⟩, ⟨136, true, (19759/50000)⟩, ⟨479, false, (40741/125000)⟩, ⟨347, false, (203739/500000)⟩, ⟨367, false, (108169/500000)⟩, ⟨347, true, (170201/500000)⟩, ⟨249, true, (370643/500000)⟩, ⟨247, true, (176527/500000)⟩, ⟨124, true, (74331/100000)⟩, ⟨126, false, (564827/1000000)⟩, ⟨349, true, (147119/200000)⟩, ⟨134, true, (28501/40000)⟩, ⟨167, true, (4507/40000)⟩, ⟨236, true, (59789/500000)⟩, ⟨679, true, (27149/200000)⟩, ⟨479, true, (64713/250000)⟩, ⟨136, false, (96921/200000)⟩, ⟨346, false, (137591/1000000)⟩, ⟨157, false, (322871/1000000)⟩, ⟨369, false, (462799/1000000)⟩, ⟨146, true, (191007/1000000)⟩, ⟨179, true, (96971/1000000)⟩, ⟨237, true, (117581/1000000)⟩, ⟨135, false, (700201/1000000)⟩, ⟨13, true, (105737/500000)⟩, ⟨348, true, (51409/500000)⟩, ⟨147, true, (43319/200000)⟩, ⟨149, true, (115779/1000000)⟩, ⟨139, true, (79/625)⟩, ⟨368, false, (32969/200000)⟩, ⟨679, false, (3987/25000)⟩, ⟨389, false, (72574690793/125000000000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨358, false, (70169/200000)⟩, ⟨349, false, (379664532401/500000000000)⟩, ⟨134, false, (20236134853/25000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨15, false, (285692370183/500000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨145, true, (4763865147/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 30, 31, 32, 35, 37, 44, 45, 46, 47, 50, 60, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [16, 53, 10, 33, 39], ⟨137, true, (143931/1000000)⟩⟩, ⟨.polynomial 15, [1, 26, 57, 17, 44], ⟨346, true, (55309/500000)⟩⟩, ⟨.polynomial 86, [2, 52, 14, 32, 10], ⟨248, true, (37627/200000)⟩⟩, ⟨.polynomial 87, [3, 23, 15, 18, 45], ⟨347, true, (340549/1000000)⟩⟩, ⟨.polynomial 88, [20, 55, 2, 35, 12], ⟨146, true, (11071/50000)⟩⟩, ⟨.polynomial 19, [45, 12, 1, 37, 20], ⟨147, false, (305049/1000000)⟩⟩, ⟨.polynomial 89, [4, 26, 21, 57, 14], ⟨469, true, (238157/1000000)⟩⟩, ⟨.polynomial 22, [62, 55, 61, 10, 45], ⟨156, true, (310329/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (310329/1000000)⟩, ⟨469, true, (238157/1000000)⟩, ⟨147, false, (305049/1000000)⟩, ⟨146, true, (11071/50000)⟩, ⟨347, true, (340549/1000000)⟩, ⟨248, true, (37627/200000)⟩, ⟨346, true, (55309/500000)⟩, ⟨137, true, (143931/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [37, 57, 66, 63, 52], ⟨139, true, (70039/500000)⟩⟩, ⟨.polynomial 90, [25, 58, 0, 61, 37], ⟨149, true, (66379/500000)⟩⟩, ⟨.polynomial 91, [2, 36, 59, 27, 33], ⟨169, true, (125659/1000000)⟩⟩, ⟨.polynomial 92, [29, 6, 67, 17, 25], ⟨346, true, (111943/1000000)⟩⟩, ⟨.polynomial 92, [26, 34, 68, 18, 7], ⟨236, false, (46251/250000)⟩⟩, ⟨.polynomial 93, [64, 2, 6, 30, 48], ⟨146, true, (120769/500000)⟩⟩, ⟨.polynomial 94, [31, 59, 3, 60, 49], ⟨168, true, (138983/1000000)⟩⟩, ⟨.polynomial 95, [11, 32, 14, 66, 9], ⟨367, true, (169667/1000000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (169667/1000000)⟩, ⟨168, true, (138983/1000000)⟩, ⟨146, true, (120769/500000)⟩, ⟨236, false, (46251/250000)⟩, ⟨346, true, (111943/1000000)⟩, ⟨169, true, (125659/1000000)⟩, ⟨149, true, (66379/500000)⟩, ⟨139, true, (70039/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [12, 33, 15, 67, 25], ⟨147, true, (239241/1000000)⟩⟩, ⟨.polynomial 96, [13, 43, 70, 0, 24], ⟨137, true, (33917/200000)⟩⟩, ⟨.polynomial 97, [68, 44, 38, 65, 12], ⟨789, true, (83803/500000)⟩⟩, ⟨.polynomial 98, [34, 0, 72, 23, 26], ⟨389, true, (12169/25000)⟩⟩, ⟨.polynomial 98, [35, 1, 73, 24, 56], ⟨479, true, (1093/4000)⟩⟩, ⟨.polynomial 99, [11, 40, 14, 47, 28], ⟨169, true, (126149/1000000)⟩⟩, ⟨.polynomial 100, [15, 3, 1, 67, 57], ⟨489, true, (102409/250000)⟩⟩, ⟨.polynomial 101, [1, 4, 49, 68, 58], ⟨189, true, (47281/250000)⟩⟩]
def state18 : List Endpoint := [⟨189, true, (47281/250000)⟩, ⟨489, true, (102409/250000)⟩, ⟨169, true, (126149/1000000)⟩, ⟨479, true, (1093/4000)⟩, ⟨389, true, (12169/25000)⟩, ⟨789, true, (83803/500000)⟩, ⟨137, true, (33917/200000)⟩, ⟨147, true, (239241/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨189, true, (47281/250000)⟩, ⟨489, true, (102409/250000)⟩, ⟨169, true, (126149/1000000)⟩, ⟨389, true, (12169/25000)⟩, ⟨789, true, (83803/500000)⟩, ⟨137, true, (33917/200000)⟩, ⟨367, true, (169667/1000000)⟩, ⟨168, true, (138983/1000000)⟩, ⟨146, true, (120769/500000)⟩, ⟨236, false, (46251/250000)⟩, ⟨346, true, (111943/1000000)⟩, ⟨149, true, (66379/500000)⟩, ⟨139, true, (70039/500000)⟩, ⟨469, true, (238157/1000000)⟩, ⟨248, true, (37627/200000)⟩, ⟨234, true, (72331/500000)⟩, ⟨239, true, (30307/200000)⟩, ⟨235, true, (100979/500000)⟩, ⟨138, true, (437807/1000000)⟩, ⟨479, false, (40741/125000)⟩, ⟨367, false, (108169/500000)⟩, ⟨249, true, (370643/500000)⟩, ⟨247, true, (176527/500000)⟩, ⟨124, true, (74331/100000)⟩, ⟨126, false, (564827/1000000)⟩, ⟨349, true, (147119/200000)⟩, ⟨167, true, (4507/40000)⟩, ⟨136, false, (96921/200000)⟩, ⟨346, false, (137591/1000000)⟩, ⟨369, false, (462799/1000000)⟩, ⟨179, true, (96971/1000000)⟩, ⟨237, true, (117581/1000000)⟩, ⟨368, false, (32969/200000)⟩, ⟨679, false, (3987/25000)⟩, ⟨138, false, (58705657591/100000000000)⟩, ⟨345, false, (70169/200000)⟩, ⟨249, false, (218141/250000)⟩, ⟨124, false, (26526034117/31250000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (129831/200000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 21, 24, 25, 26, 29, 31, 33, 35, 36, 37, 38, 39, 41, 45, 46, 48, 50, 51, 58, 59, 61, 65, 66, 67, 69, 70, 71, 75, 77, 78, 79, 80, 81] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [4, 15, 3, 22, 42, 14, 36], ⟨378, true, (24479/100000)⟩⟩, ⟨.polynomial 103, [41, 22, 1, 23, 31, 15, 38], ⟨789, true, (181371/1000000)⟩⟩, ⟨.polynomial 38, [25, 45, 10, 19, 47, 46, 37], ⟨126, true, (508143/1000000)⟩⟩, ⟨.polynomial 104, [40, 35, 11, 49, 48, 21, 0], ⟨348, false, (75517/500000)⟩⟩, ⟨.polynomial 105, [12, 46, 30, 29, 45, 16, 33], ⟨147, true, (255777/1000000)⟩⟩, ⟨.polynomial 45, [44, 16, 3, 13, 43, 0, 38], ⟨148, true, (100253/200000)⟩⟩, ⟨.polynomial 106, [32, 31, 12, 17, 11, 19, 25], ⟨136, true, (111831/250000)⟩⟩, ⟨.polynomial 107, [12, 8, 47, 32, 6, 18, 26], ⟨138, true, (261371/500000)⟩⟩]
def state19 : List Endpoint := [⟨138, true, (261371/500000)⟩, ⟨136, true, (111831/250000)⟩, ⟨148, true, (100253/200000)⟩, ⟨147, true, (255777/1000000)⟩, ⟨348, false, (75517/500000)⟩, ⟨126, true, (508143/1000000)⟩, ⟨789, true, (181371/1000000)⟩, ⟨378, true, (24479/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 108, [23, 34, 30, 1, 39, 16, 32], ⟨347, true, (179373/500000)⟩⟩, ⟨.polynomial 109, [40, 11, 51, 6, 25, 35, 36], ⟨279, true, (81679/500000)⟩⟩, ⟨.polynomial 110, [32, 10, 0, 4, 31, 50, 29], ⟨128, true, (33381/50000)⟩⟩, ⟨.polynomial 111, [21, 51, 52, 3, 2, 18, 31], ⟨148, true, (503311/1000000)⟩⟩, ⟨.polynomial 50, [3, 12, 54, 0, 37, 52, 46], ⟨479, true, (77959/250000)⟩⟩, ⟨.polynomial 112, [54, 13, 0, 20, 26, 53, 46], ⟨148, true, (130231/250000)⟩⟩, ⟨.polynomial 113, [23, 59, 42], ⟨234, false, (45919/200000)⟩⟩, ⟨.polynomial 114, [0, 61, 11], ⟨248, false, (287629/1000000)⟩⟩]
def state20 : List Endpoint := [⟨248, false, (287629/1000000)⟩, ⟨234, false, (45919/200000)⟩, ⟨148, true, (130231/250000)⟩, ⟨479, true, (77959/250000)⟩, ⟨148, true, (503311/1000000)⟩, ⟨128, true, (33381/50000)⟩, ⟨279, true, (81679/500000)⟩, ⟨347, true, (179373/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨248, false, (287629/1000000)⟩, ⟨148, true, (130231/250000)⟩, ⟨128, true, (33381/50000)⟩, ⟨124, false, (26526034117/31250000000)⟩]
theorem retainChecked21 : references state20 [0, 2, 5, 53] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 115, [0, 2, 1], ⟨124, true, (180183/200000)⟩⟩]
def state21 : List Endpoint := [⟨124, true, (180183/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  exact false_of_endpoints (index := areaIndex (2,4,1))
    (l := 0) (u := 4) (low := (180183/200000)) (high := (26526034117/31250000000))
    hstate21 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRmmmppmpm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmp
