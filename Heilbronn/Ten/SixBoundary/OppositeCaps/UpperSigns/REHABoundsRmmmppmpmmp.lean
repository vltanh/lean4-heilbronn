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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHABoundsRmmmppmpmm

/-! The scalar contradiction of the RE/HA route BoundsRmmmppmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpmmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-8503995295027/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((1745226847117/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-21681807801/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-1030557993/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-13309229917/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((21271027957017/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4780188792471/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((8961747622829/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411273663349/627500000000))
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

def seeds : List Endpoint := [⟨578, false, (41846171881/63001000000)⟩, ⟨145, false, (23201/50000)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (15595667006037/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨38, false, (65171503/125500000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (10449999/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1745909251749/6275000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨34, true, (216226336651/627500000000)⟩, ⟨26, true, (3129938467/31500500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (41846171881/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((41846171881/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (4258658373251/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4258658373251/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1944855587423/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1944855587423/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (4302351323251/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((4302351323251/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2600526981/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2600526981/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (23201/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((23201/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2600526981/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2600526981/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5270219271/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5270219271/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (15595667006037/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((15595667006037/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2600526981/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2600526981/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (411273663349/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((411273663349/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12873641487/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12873641487/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (65171503/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((65171503/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (10449999/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((10449999/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1745909251749/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1745909251749/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26799/50000))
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (26799/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-26799/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (216226336651/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-216226336651/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (3129938467/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-3129938467/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [85, 80, 65], ⟨24, true, (285361/1000000)⟩⟩, ⟨.polynomial 1, [20, 78, 33], ⟨78, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [17, 67, 45], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [16, 68, 42], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [17, 68, 63], ⟨479, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [13, 61, 48], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 6, [94, 82, 93, 88, 31], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [91, 84, 90, 86, 29], ⟨37, true, (124947/1000000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (124947/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨136, false, (138099/200000)⟩, ⟨479, false, (100899/200000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨78, false, (100899/200000)⟩, ⟨24, true, (285361/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 84, 86, 85, 30], ⟨78, true, (138063/1000000)⟩⟩, ⟨.polynomial 9, [97, 75, 95, 78, 36], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 10, [9, 70, 96, 73, 25], ⟨29, true, (51957/500000)⟩⟩, ⟨.polynomial 11, [77, 70, 75, 71, 24], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [100, 63, 95, 80, 36], ⟨235, true, (145953/1000000)⟩⟩, ⟨.polynomial 13, [97, 65, 96, 69, 22], ⟨36, true, (44121/250000)⟩⟩, ⟨.polynomial 14, [4, 68, 82, 71, 18], ⟨234, true, (54261/500000)⟩⟩, ⟨.polynomial 15, [96, 80, 95, 81, 42], ⟨146, true, (131143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (131143/1000000)⟩, ⟨234, true, (54261/500000)⟩, ⟨36, true, (44121/250000)⟩, ⟨235, true, (145953/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (51957/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨78, true, (138063/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 52, 69, 60, 17], ⟨359, true, (8167/50000)⟩⟩, ⟨.polynomial 17, [70, 51, 69, 54, 22], ⟨156, true, (81593/500000)⟩⟩, ⟨.polynomial 18, [104, 60, 90, 84, 39], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 19, [76, 55, 68, 66, 25], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 20, [73, 50, 70, 2, 14], ⟨157, true, (94167/1000000)⟩⟩, ⟨.polynomial 21, [100, 53, 98, 59, 19], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 22, [86, 70, 81, 77, 17], ⟨237, true, (102863/1000000)⟩⟩, ⟨.polynomial 23, [16, 74, 99, 91, 34], ⟨38, true, (11307/100000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (11307/100000)⟩, ⟨237, true, (102863/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨157, true, (94167/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (81593/500000)⟩, ⟨359, true, (8167/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 52, 15, 58, 24], ⟨68, true, (116501/1000000)⟩⟩, ⟨.polynomial 25, [56, 1, 73, 101, 8, 16, 43], ⟨357, true, (55681/500000)⟩⟩, ⟨.polynomial 26, [10, 85, 56, 89, 67, 7, 22], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 27, [26, 79, 92, 110, 107, 14, 36], ⟨26, true, (193867/1000000)⟩⟩, ⟨.polynomial 28, [93, 2, 69, 15, 92, 80, 37], ⟨267, true, (107489/1000000)⟩⟩, ⟨.polynomial 29, [14, 62, 92, 81, 96, 75, 36], ⟨256, true, (24367/200000)⟩⟩, ⟨.polynomial 30, [94, 59, 89, 14, 93, 60, 27], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 31, [114, 59, 82, 102, 7, 66, 50], ⟨367, true, (9847/100000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (9847/100000)⟩, ⟨479, true, (18589/125000)⟩, ⟨256, true, (24367/200000)⟩, ⟨267, true, (107489/1000000)⟩, ⟨26, true, (193867/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨357, true, (55681/500000)⟩, ⟨68, true, (116501/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨367, true, (9847/100000)⟩, ⟨479, true, (18589/125000)⟩, ⟨256, true, (24367/200000)⟩, ⟨267, true, (107489/1000000)⟩, ⟨26, true, (193867/1000000)⟩, ⟨147, true, (62113/500000)⟩, ⟨68, true, (116501/1000000)⟩, ⟨38, true, (11307/100000)⟩, ⟨237, true, (102863/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨157, true, (94167/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (81593/500000)⟩, ⟨359, true, (8167/50000)⟩, ⟨36, true, (44121/250000)⟩, ⟨235, true, (145953/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (51957/500000)⟩, ⟨37, true, (124947/1000000)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (15595667006037/25100000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (10449999/25100000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 24, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 62, 63, 66, 68, 70, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 115, 118, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 3, 12, 51, 69, 45, 32], ⟨679, true, (97801/1000000)⟩⟩, ⟨.polynomial 33, [66, 46, 56, 1, 62, 52, 26], ⟨567, true, (25087/250000)⟩⟩, ⟨.polynomial 34, [61, 75, 81, 58, 9, 48, 43], ⟨789, true, (28809/250000)⟩⟩, ⟨.polynomial 35, [7, 85, 73], ⟨24, true, (379867/1000000)⟩⟩, ⟨.polynomial 36, [19, 86, 67], ⟨34, true, (90621/250000)⟩⟩, ⟨.polynomial 37, [86, 85, 14], ⟨45, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [87, 82, 11], ⟨14, true, (155113/500000)⟩⟩, ⟨.polynomial 39, [89, 13, 57], ⟨48, true, (302501/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (302501/1000000)⟩, ⟨14, true, (155113/500000)⟩, ⟨45, true, (288863/1000000)⟩, ⟨34, true, (90621/250000)⟩, ⟨24, true, (379867/1000000)⟩, ⟨789, true, (28809/250000)⟩, ⟨567, true, (25087/250000)⟩, ⟨679, true, (97801/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [89, 81, 9], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 41, [89, 83, 7], ⟨56, true, (71587/250000)⟩⟩, ⟨.polynomial 42, [18, 76, 66], ⟨239, true, (288863/1000000)⟩⟩, ⟨.polynomial 43, [81, 13, 65], ⟨245, true, (61567/200000)⟩⟩, ⟨.polynomial 44, [82, 15, 63], ⟨247, true, (293489/1000000)⟩⟩, ⟨.polynomial 45, [76, 13, 64], ⟨347, true, (28447/100000)⟩⟩, ⟨.polynomial 46, [72, 14, 59], ⟨136, true, (28447/100000)⟩⟩, ⟨.polynomial 47, [13, 62, 59], ⟨578, true, (71587/250000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (71587/250000)⟩, ⟨136, true, (28447/100000)⟩, ⟨347, true, (28447/100000)⟩, ⟨247, true, (293489/1000000)⟩, ⟨245, true, (61567/200000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨56, true, (71587/250000)⟩, ⟨49, true, (41839/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [9, 55], ⟨15, true, (11147/100000)⟩⟩, ⟨.polynomial 49, [66, 48], ⟨248, true, (109543/1000000)⟩⟩, ⟨.polynomial 50, [2, 41], ⟨357, true, (9779/62500)⟩⟩, ⟨.polynomial 51, [83], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 52, [85], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [64, 91, 103, 25, 63, 59], ⟨16, false, (151531/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [65, 92, 104, 26, 106, 54], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [66, 93, 105, 27, 41, 53], ⟨269, false, (78277/125000)⟩⟩]
def state6 : List Endpoint := [⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨16, false, (151531/250000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (9779/62500)⟩, ⟨248, true, (109543/1000000)⟩, ⟨15, true, (11147/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [67, 94, 106, 28, 17, 95], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [68, 95, 107, 29, 16, 94], ⟨469, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [69, 96, 108, 30, 104, 93, 78], ⟨569, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 8, 107, 46, 102, 84, 75], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 84, 101, 47, 22, 93, 80], ⟨457, true, (2132/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [69, 85, 102, 48, 19, 89, 2], ⟨567, true, (118831/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [69, 1, 110, 111, 22, 109], ⟨78, true, (70699/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [70, 2, 111, 112, 74, 64], ⟨247, false, (293593/500000)⟩⟩]
def state7 : List Endpoint := [⟨247, false, (293593/500000)⟩, ⟨78, true, (70699/500000)⟩, ⟨567, true, (118831/1000000)⟩, ⟨457, true, (2132/15625)⟩, ⟨179, true, (22547/200000)⟩, ⟨569, true, (118069/1000000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [71, 3, 112, 113, 68, 85], ⟨578, false, (614559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 80, 39, 23, 118, 49, 105], ⟨236, true, (50019/500000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [12, 79, 108, 110, 25, 45, 8], ⟨479, true, (150919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 32, 108, 4, 120, 107, 24], ⟨237, true, (124597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [70, 92, 102, 0, 24, 101, 88], ⟨457, true, (71253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [70, 91, 39, 107, 109, 99, 96], ⟨368, true, (3731/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 43, 55, 25, 105, 90, 86], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 90, 42, 109, 106, 91, 0], ⟨569, true, (63317/500000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (63317/500000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨368, true, (3731/31250)⟩, ⟨457, true, (71253/500000)⟩, ⟨237, true, (124597/1000000)⟩, ⟨479, true, (150919/1000000)⟩, ⟨236, true, (50019/500000)⟩, ⟨578, false, (614559/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (63317/500000)⟩, ⟨368, true, (3731/31250)⟩, ⟨457, true, (71253/500000)⟩, ⟨237, true, (124597/1000000)⟩, ⟨479, true, (150919/1000000)⟩, ⟨236, true, (50019/500000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨567, true, (118831/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (109543/1000000)⟩, ⟨15, true, (11147/100000)⟩, ⟨136, true, (28447/100000)⟩, ⟨347, true, (28447/100000)⟩, ⟨247, true, (293489/1000000)⟩, ⟨34, true, (90621/250000)⟩, ⟨24, true, (379867/1000000)⟩, ⟨679, true, (97801/1000000)⟩, ⟨267, true, (107489/1000000)⟩, ⟨38, true, (11307/100000)⟩, ⟨157, true, (94167/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨156, true, (81593/500000)⟩, ⟨359, true, (8167/50000)⟩, ⟨235, true, (145953/1000000)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 27, 35, 36, 39, 43, 47, 50, 51, 52, 53, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 77, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [41, 4, 68, 19, 73, 27], ⟨127, true, (106183/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [41, 26, 0, 71, 6, 63, 18], ⟨367, true, (57539/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [14, 53, 25, 1, 75, 12], ⟨147, true, (62861/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [15, 54, 26, 2, 74, 29, 12], ⟨479, true, (50847/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [16, 55, 27, 3, 73, 57, 4], ⟨579, true, (15781/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 27, 73, 28, 88, 82, 81], ⟨17, true, (120623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [43, 64, 68, 71, 26, 88], ⟨36, true, (22509/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 65, 69, 72, 10, 26, 77], ⟨267, true, (27903/200000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (27903/200000)⟩, ⟨36, true, (22509/125000)⟩, ⟨17, true, (120623/1000000)⟩, ⟨579, true, (15781/125000)⟩, ⟨479, true, (50847/250000)⟩, ⟨147, true, (62861/500000)⟩, ⟨367, true, (57539/500000)⟩, ⟨127, true, (106183/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [45, 66, 70, 73, 68, 4, 3], ⟨679, true, (121787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 6, 70, 27, 93, 30, 92], ⟨27, true, (123437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [46, 7, 71, 28, 47, 24], ⟨457, false, (727/2000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,4, true⟩, [45, 63, 12, 73, 48, 75], ⟨346, false, (259381/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [46, 64, 13, 74, 25, 45], ⟨136, false, (8897/15625)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 64, 11, 74, 49, 1], ⟨347, false, (632547/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [1, 65, 12, 75, 80, 24], ⟨147, true, (4233/31250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [2, 66, 13, 76, 78, 43], ⟨157, true, (114193/1000000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (114193/1000000)⟩, ⟨147, true, (4233/31250)⟩, ⟨347, false, (632547/1000000)⟩, ⟨136, false, (8897/15625)⟩, ⟨346, false, (259381/1000000)⟩, ⟨457, false, (727/2000)⟩, ⟨27, true, (123437/1000000)⟩, ⟨679, true, (121787/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [22, 66, 68, 23, 46, 19, 90], ⟨236, true, (52897/500000)⟩⟩, ⟨.polynomial 53, [73, 8], ⟨249, true, (721637/1000000)⟩⟩, ⟨.polynomial 54, [8, 97, 88], ⟨25, true, (309437/1000000)⟩⟩, ⟨.polynomial 55, [12, 100, 84], ⟨34, true, (45759/125000)⟩⟩, ⟨.polynomial 56, [100, 99, 22], ⟨45, true, (164253/500000)⟩⟩, ⟨.polynomial 57, [101, 15, 6], ⟨14, true, (349079/1000000)⟩⟩, ⟨.polynomial 58, [101, 97, 29], ⟨56, true, (304831/1000000)⟩⟩, ⟨.polynomial 59, [17, 98, 74], ⟨16, true, (306623/1000000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (306623/1000000)⟩, ⟨56, true, (304831/1000000)⟩, ⟨14, true, (349079/1000000)⟩, ⟨45, true, (164253/500000)⟩, ⟨34, true, (45759/125000)⟩, ⟨25, true, (309437/1000000)⟩, ⟨249, true, (721637/1000000)⟩, ⟨236, true, (52897/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [27, 92, 84], ⟨239, true, (310597/1000000)⟩⟩, ⟨.polynomial 61, [97, 17, 81], ⟨247, true, (65103/200000)⟩⟩, ⟨.polynomial 4, [67, 94, 22], ⟨247, false, (580107/1000000)⟩⟩, ⟨.polynomial 4, [68, 1, 95], ⟨479, false, (22899/50000)⟩⟩, ⟨.polynomial 62, [98, 96, 23], ⟨259, true, (39031/125000)⟩⟩, ⟨.polynomial 63, [94, 27, 85], ⟨347, true, (150539/500000)⟩⟩, ⟨.polynomial 64, [92, 31, 82], ⟨358, true, (19087/62500)⟩⟩, ⟨.polynomial 65, [92, 29, 82], ⟨136, true, (150539/500000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (150539/500000)⟩, ⟨358, true, (19087/62500)⟩, ⟨347, true, (150539/500000)⟩, ⟨259, true, (39031/125000)⟩, ⟨479, false, (22899/50000)⟩, ⟨247, false, (580107/1000000)⟩, ⟨247, true, (65103/200000)⟩, ⟨239, true, (310597/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [93, 92, 40], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 67, [40, 85, 83], ⟨578, true, (304831/1000000)⟩⟩, ⟨.polynomial 6, [118, 112, 15, 58, 82], ⟨28, true, (56777/500000)⟩⟩, ⟨.polynomial 7, [15, 114, 117, 115, 81], ⟨37, true, (31999/250000)⟩⟩, ⟨.polynomial 10, [57, 63, 119, 18, 78], ⟨29, true, (59347/500000)⟩⟩, ⟨.polynomial 68, [111, 19, 12, 52, 75], ⟨234, true, (57693/500000)⟩⟩, ⟨.polynomial 11, [111, 106, 12, 65, 79], ⟨127, true, (54867/500000)⟩⟩, ⟨.polynomial 69, [113, 68, 14, 8, 70], ⟨235, true, (162147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (162147/1000000)⟩, ⟨127, true, (54867/500000)⟩, ⟨234, true, (57693/500000)⟩, ⟨29, true, (59347/500000)⟩, ⟨37, true, (31999/250000)⟩, ⟨28, true, (56777/500000)⟩, ⟨578, true, (304831/1000000)⟩, ⟨139, true, (59747/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨235, true, (162147/1000000)⟩, ⟨127, true, (54867/500000)⟩, ⟨234, true, (57693/500000)⟩, ⟨29, true, (59347/500000)⟩, ⟨37, true, (31999/250000)⟩, ⟨28, true, (56777/500000)⟩, ⟨578, true, (304831/1000000)⟩, ⟨139, true, (59747/200000)⟩, ⟨136, true, (150539/500000)⟩, ⟨358, true, (19087/62500)⟩, ⟨347, true, (150539/500000)⟩, ⟨259, true, (39031/125000)⟩, ⟨479, false, (22899/50000)⟩, ⟨247, false, (580107/1000000)⟩, ⟨247, true, (65103/200000)⟩, ⟨239, true, (310597/1000000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨56, true, (304831/1000000)⟩, ⟨14, true, (349079/1000000)⟩, ⟨45, true, (164253/500000)⟩, ⟨249, true, (721637/1000000)⟩, ⟨236, true, (52897/500000)⟩, ⟨157, true, (114193/1000000)⟩, ⟨347, false, (632547/1000000)⟩, ⟨136, false, (8897/15625)⟩, ⟨346, false, (259381/1000000)⟩, ⟨457, false, (727/2000)⟩, ⟨679, true, (121787/1000000)⟩, ⟨267, true, (27903/200000)⟩, ⟨17, true, (120623/1000000)⟩, ⟨579, true, (15781/125000)⟩, ⟨479, true, (50847/250000)⟩, ⟨569, true, (63317/500000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (11147/100000)⟩, ⟨24, true, (379867/1000000)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2600526981/3150050000)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 35, 36, 40, 46, 51, 52, 53, 54, 56, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [18, 78, 86, 79, 57], ⟨146, true, (35147/250000)⟩⟩, ⟨.polynomial 70, [20, 62, 39, 66, 38], ⟨59, true, (66859/500000)⟩⟩, ⟨.polynomial 16, [77, 63, 73, 67, 39], ⟨359, true, (24769/100000)⟩⟩, ⟨.polynomial 19, [77, 64, 10, 70, 39], ⟨149, true, (14069/100000)⟩⟩, ⟨.polynomial 21, [89, 10, 88, 66, 30], ⟨78, true, (14937/100000)⟩⟩, ⟨.polynomial 22, [19, 73, 81, 15, 17], ⟨237, true, (127239/1000000)⟩⟩, ⟨.polynomial 23, [11, 15, 89, 86, 54], ⟨38, true, (60093/500000)⟩⟩, ⟨.polynomial 71, [10, 3, 89, 27, 61], ⟨129, true, (101521/1000000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (101521/1000000)⟩, ⟨38, true, (60093/500000)⟩, ⟨237, true, (127239/1000000)⟩, ⟨78, true, (14937/100000)⟩, ⟨149, true, (14069/100000)⟩, ⟨359, true, (24769/100000)⟩, ⟨59, true, (66859/500000)⟩, ⟨146, true, (35147/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 72, [69, 93, 4, 92, 73, 37, 45], ⟨79, true, (107683/1000000)⟩⟩, ⟨.polynomial 26, [8, 85, 68, 29, 73, 1, 43], ⟨147, true, (71563/500000)⟩⟩, ⟨.polynomial 27, [49, 80, 88, 97, 96, 10, 56], ⟨26, true, (108027/500000)⟩⟩, ⟨.polynomial 29, [13, 43, 31, 81, 26, 77, 55], ⟨256, true, (66991/500000)⟩⟩, ⟨.polynomial 34, [21, 3, 95, 80, 5, 42, 68], ⟨789, true, (128467/1000000)⟩⟩, ⟨.polynomial 35, [2, 99, 91], ⟨24, true, (201027/500000)⟩⟩, ⟨.polynomial 40, [99, 5, 45], ⟨49, true, (404071/1000000)⟩⟩, ⟨.polynomial 42, [9, 91, 83], ⟨239, true, (313239/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (313239/1000000)⟩, ⟨49, true, (404071/1000000)⟩, ⟨24, true, (201027/500000)⟩, ⟨789, true, (128467/1000000)⟩, ⟨256, true, (66991/500000)⟩, ⟨26, true, (108027/500000)⟩, ⟨147, true, (71563/500000)⟩, ⟨79, true, (107683/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 73, [0, 57], ⟨123, true, (24687/200000)⟩⟩, ⟨.polynomial 49, [79, 30], ⟨248, true, (120789/1000000)⟩⟩, ⟨.polynomial 50, [24, 61], ⟨357, true, (166563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [76, 97, 105, 8, 22, 69], ⟨269, false, (19507/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [77, 98, 106, 9, 5, 40], ⟨469, true, (6069/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [78, 99, 107, 10, 19, 32, 86], ⟨569, true, (64019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 3, 106, 26, 104, 29, 83], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [78, 91, 14, 27, 40, 93, 1], ⟨567, true, (122589/1000000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (122589/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨569, true, (64019/500000)⟩, ⟨469, true, (6069/40000)⟩, ⟨269, false, (19507/31250)⟩, ⟨357, true, (166563/1000000)⟩, ⟨248, true, (120789/1000000)⟩, ⟨123, true, (24687/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 11, 15, 19, 113, 104, 8], ⟨237, true, (32633/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [77, 91, 13, 103, 105, 97, 34], ⟨368, true, (123137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [77, 16, 27, 40, 37, 91, 87], ⟨579, true, (128801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [40, 91, 55, 105, 38, 92, 0], ⟨569, true, (2092/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [78, 59, 104, 42, 107, 20], ⟨127, true, (111339/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [78, 51, 0, 106, 50, 99, 37], ⟨367, true, (117879/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [65, 89, 58, 1, 50, 26, 9], ⟨479, true, (114361/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [66, 90, 59, 2, 42, 92, 3], ⟨579, true, (132737/1000000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (132737/1000000)⟩, ⟨479, true, (114361/500000)⟩, ⟨367, true, (117879/1000000)⟩, ⟨127, true, (111339/1000000)⟩, ⟨569, true, (2092/15625)⟩, ⟨579, true, (128801/1000000)⟩, ⟨368, true, (123137/1000000)⟩, ⟨237, true, (32633/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨579, true, (132737/1000000)⟩, ⟨479, true, (114361/500000)⟩, ⟨367, true, (117879/1000000)⟩, ⟨569, true, (2092/15625)⟩, ⟨368, true, (123137/1000000)⟩, ⟨237, true, (32633/250000)⟩, ⟨567, true, (122589/1000000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨269, false, (19507/31250)⟩, ⟨248, true, (120789/1000000)⟩, ⟨123, true, (24687/200000)⟩, ⟨24, true, (201027/500000)⟩, ⟨147, true, (71563/500000)⟩, ⟨129, true, (101521/1000000)⟩, ⟨149, true, (14069/100000)⟩, ⟨359, true, (24769/100000)⟩, ⟨235, true, (162147/1000000)⟩, ⟨234, true, (57693/500000)⟩, ⟨347, true, (150539/500000)⟩, ⟨247, true, (65103/200000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨157, true, (114193/1000000)⟩, ⟨347, false, (632547/1000000)⟩, ⟨136, false, (8897/15625)⟩, ⟨346, false, (259381/1000000)⟩, ⟨679, true, (121787/1000000)⟩, ⟨267, true, (27903/200000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 6, 7, 8, 9, 12, 14, 15, 18, 22, 24, 28, 29, 32, 34, 42, 46, 48, 54, 55, 56, 57, 59, 60, 65, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 25, 64, 26, 76, 20, 70], ⟨17, true, (62413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [37, 55, 59, 62, 6, 20, 66], ⟨267, true, (147123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [38, 56, 60, 63, 58, 3, 2], ⟨679, true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [38, 15, 60, 21, 80, 14, 79], ⟨27, true, (3931/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [26, 56, 6, 65, 63, 59, 25], ⟨156, true, (177941/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [28, 52, 7, 62, 64, 0], ⟨157, true, (58301/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [33, 52, 54, 12, 22, 11, 74], ⟨236, true, (109143/1000000)⟩⟩, ⟨.polynomial 53, [59, 4], ⟨249, true, (145603/200000)⟩⟩]
def state18 : List Endpoint := [⟨249, true, (145603/200000)⟩, ⟨236, true, (109143/1000000)⟩, ⟨157, true, (58301/500000)⟩, ⟨156, true, (177941/1000000)⟩, ⟨27, true, (3931/31250)⟩, ⟨679, true, (25633/200000)⟩, ⟨267, true, (147123/1000000)⟩, ⟨17, true, (62413/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [81, 7, 20], ⟨14, true, (45119/125000)⟩⟩, ⟨.polynomial 58, [81, 78, 15], ⟨56, true, (308589/1000000)⟩⟩, ⟨.polynomial 59, [9, 79, 57], ⟨16, true, (155413/500000)⟩⟩, ⟨.polynomial 60, [16, 75, 67], ⟨239, true, (79133/250000)⟩⟩, ⟨.polynomial 61, [78, 10, 64], ⟨247, true, (333123/1000000)⟩⟩, ⟨.polynomial 4, [52, 77, 14], ⟨247, false, (554773/1000000)⟩⟩, ⟨.polynomial 4, [53, 1, 78], ⟨479, false, (112593/250000)⟩⟩, ⟨.polynomial 62, [80, 79, 15], ⟨259, true, (318737/1000000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (318737/1000000)⟩, ⟨479, false, (112593/250000)⟩, ⟨247, false, (554773/1000000)⟩, ⟨247, true, (333123/1000000)⟩, ⟨239, true, (79133/250000)⟩, ⟨16, true, (155413/500000)⟩, ⟨56, true, (308589/1000000)⟩, ⟨14, true, (45119/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [74, 20, 64], ⟨358, true, (309137/1000000)⟩⟩, ⟨.polynomial 65, [74, 19, 64], ⟨136, true, (303879/1000000)⟩⟩, ⟨.polynomial 66, [75, 74, 25], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 67, [25, 67, 65], ⟨578, true, (308589/1000000)⟩⟩, ⟨.polynomial 10, [31, 33, 96, 12, 60], ⟨29, true, (61907/500000)⟩⟩, ⟨.polynomial 74, [38, 85, 9, 8, 60], ⟨237, true, (26509/200000)⟩⟩, ⟨.polynomial 68, [90, 14, 10, 31, 59], ⟨234, true, (60433/500000)⟩⟩, ⟨.polynomial 69, [91, 38, 11, 6, 54], ⟨235, true, (178123/1000000)⟩⟩]
def state20 : List Endpoint := [⟨235, true, (178123/1000000)⟩, ⟨234, true, (60433/500000)⟩, ⟨237, true, (26509/200000)⟩, ⟨29, true, (61907/500000)⟩, ⟨578, true, (308589/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (303879/1000000)⟩, ⟨358, true, (309137/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [15, 90, 98, 91, 69], ⟨146, true, (142189/1000000)⟩⟩, ⟨.polynomial 75, [2, 0, 91, 87, 65], ⟨346, true, (23311/250000)⟩⟩, ⟨.polynomial 76, [92, 27, 18, 78, 12], ⟨469, true, (160383/1000000)⟩⟩, ⟨.polynomial 77, [90, 41, 89, 80, 61], ⟨145, true, (125727/1000000)⟩⟩, ⟨.polynomial 19, [90, 77, 9, 0, 57], ⟨149, true, (5679/40000)⟩⟩, ⟨.polynomial 78, [16, 36, 93, 41, 14], ⟨127, true, (114489/1000000)⟩⟩, ⟨.polynomial 71, [9, 1, 100, 22, 72], ⟨129, true, (20661/200000)⟩⟩, ⟨.polynomial 79, [8, 30, 93, 27, 41, 104, 71], ⟨37, true, (129911/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (129911/1000000)⟩, ⟨129, true, (20661/200000)⟩, ⟨127, true, (114489/1000000)⟩, ⟨149, true, (5679/40000)⟩, ⟨145, true, (125727/1000000)⟩, ⟨469, true, (160383/1000000)⟩, ⟨346, true, (23311/250000)⟩, ⟨146, true, (142189/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [7, 96, 79, 24, 84, 1, 40], ⟨147, true, (72519/500000)⟩⟩, ⟨.polynomial 27, [44, 91, 99, 108, 107, 9, 69], ⟨26, true, (111851/500000)⟩⟩, ⟨.polynomial 29, [11, 37, 26, 92, 22, 88, 68], ⟨256, true, (17159/125000)⟩⟩, ⟨.polynomial 80, [46, 42, 26, 99, 111, 36, 75], ⟨79, true, (115239/1000000)⟩⟩, ⟨.polynomial 35, [2, 110, 102], ⟨24, true, (204851/500000)⟩⟩, ⟨.polynomial 38, [110, 36, 4], ⟨14, true, (22679/62500)⟩⟩, ⟨.polynomial 42, [16, 102, 94], ⟨239, true, (63709/200000)⟩⟩, ⟨.polynomial 81, [105, 78, 12], ⟨269, false, (77889/125000)⟩⟩]
def state22 : List Endpoint := [⟨269, false, (77889/125000)⟩, ⟨239, true, (63709/200000)⟩, ⟨14, true, (22679/62500)⟩, ⟨24, true, (204851/500000)⟩, ⟨79, true, (115239/1000000)⟩, ⟨256, true, (17159/125000)⟩, ⟨26, true, (111851/500000)⟩, ⟨147, true, (72519/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨269, false, (77889/125000)⟩, ⟨239, true, (63709/200000)⟩, ⟨14, true, (22679/62500)⟩, ⟨24, true, (204851/500000)⟩, ⟨79, true, (115239/1000000)⟩, ⟨256, true, (17159/125000)⟩, ⟨26, true, (111851/500000)⟩, ⟨147, true, (72519/500000)⟩, ⟨37, true, (129911/1000000)⟩, ⟨129, true, (20661/200000)⟩, ⟨127, true, (114489/1000000)⟩, ⟨149, true, (5679/40000)⟩, ⟨145, true, (125727/1000000)⟩, ⟨469, true, (160383/1000000)⟩, ⟨346, true, (23311/250000)⟩, ⟨235, true, (178123/1000000)⟩, ⟨234, true, (60433/500000)⟩, ⟨578, true, (308589/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨136, true, (303879/1000000)⟩, ⟨358, true, (309137/1000000)⟩, ⟨259, true, (318737/1000000)⟩, ⟨247, false, (554773/1000000)⟩, ⟨247, true, (333123/1000000)⟩, ⟨16, true, (155413/500000)⟩, ⟨56, true, (308589/1000000)⟩, ⟨249, true, (145603/200000)⟩, ⟨236, true, (109143/1000000)⟩, ⟨157, true, (58301/500000)⟩, ⟨679, true, (25633/200000)⟩, ⟨267, true, (147123/1000000)⟩, ⟨579, true, (132737/1000000)⟩, ⟨479, true, (114361/500000)⟩, ⟨569, true, (2092/15625)⟩, ⟨359, true, (24769/100000)⟩, ⟨347, false, (632547/1000000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 37, 38, 40, 41, 43, 55, 62, 64, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 82, [10, 30, 55], ⟨126, true, (88653/250000)⟩⟩, ⟨.polynomial 83, [15, 66, 63], ⟨345, true, (69811/250000)⟩⟩, ⟨.polynomial 49, [60, 24], ⟨248, true, (63849/500000)⟩⟩, ⟨.polynomial 50, [20, 45], ⟨357, true, (21077/125000)⟩⟩, ⟨.polynomial 51, [16], ⟨134, false, (874273/1000000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (180189/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [59, 77, 85, 12, 8, 78], ⟨146, true, (71223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 3, 84, 15, 82, 25, 64], ⟨179, true, (115051/1000000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (115051/1000000)⟩, ⟨146, true, (71223/500000)⟩, ⟨135, false, (180189/250000)⟩, ⟨134, false, (874273/1000000)⟩, ⟨357, true, (21077/125000)⟩, ⟨248, true, (63849/500000)⟩, ⟨345, true, (69811/250000)⟩, ⟨126, true, (88653/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [59, 71, 12, 16, 33, 73, 41], ⟨567, true, (31007/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [58, 71, 14, 80, 82, 76, 29], ⟨368, true, (30917/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [58, 3, 9, 81, 26, 78], ⟨346, true, (93279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [33, 71, 41, 82, 32, 72, 42], ⟨569, true, (137503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [59, 44, 81, 35, 28, 13], ⟨237, true, (133891/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [59, 41, 23, 83, 40, 78, 32], ⟨367, true, (59347/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [52, 69, 44, 24, 40, 25, 27], ⟨479, true, (116081/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [53, 70, 45, 25, 36, 72, 3], ⟨579, true, (134563/1000000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (134563/1000000)⟩, ⟨479, true, (116081/500000)⟩, ⟨367, true, (59347/500000)⟩, ⟨237, true, (133891/1000000)⟩, ⟨569, true, (137503/1000000)⟩, ⟨346, true, (93279/1000000)⟩, ⟨368, true, (30917/250000)⟩, ⟨567, true, (31007/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 45, 85, 46, 97, 40, 91], ⟨17, true, (12551/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [61, 79, 82, 6, 4, 40, 87], ⟨267, true, (149321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [62, 80, 83, 7, 81, 3, 2], ⟨679, true, (64623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [54, 79, 5, 8, 85, 31, 47], ⟨156, true, (179973/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [62, 76, 10, 85, 14, 61], ⟨136, false, (284631/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 76, 7, 85, 16, 57], ⟨347, false, (630989/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 77, 8, 86, 88, 2], ⟨157, true, (29241/250000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [60, 77, 79, 14, 38, 10, 96], ⟨236, true, (112069/1000000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (112069/1000000)⟩, ⟨157, true, (29241/250000)⟩, ⟨347, false, (630989/1000000)⟩, ⟨136, false, (284631/500000)⟩, ⟨156, true, (179973/1000000)⟩, ⟨679, true, (64623/500000)⟩, ⟨267, true, (149321/1000000)⟩, ⟨17, true, (12551/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨236, true, (112069/1000000)⟩, ⟨157, true, (29241/250000)⟩, ⟨347, false, (630989/1000000)⟩, ⟨679, true, (64623/500000)⟩, ⟨267, true, (149321/1000000)⟩, ⟨17, true, (12551/100000)⟩, ⟨579, true, (134563/1000000)⟩, ⟨479, true, (116081/500000)⟩, ⟨367, true, (59347/500000)⟩, ⟨237, true, (133891/1000000)⟩, ⟨569, true, (137503/1000000)⟩, ⟨346, true, (93279/1000000)⟩, ⟨368, true, (30917/250000)⟩, ⟨567, true, (31007/250000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨135, false, (180189/250000)⟩, ⟨248, true, (63849/500000)⟩, ⟨269, false, (77889/125000)⟩, ⟨24, true, (204851/500000)⟩, ⟨147, true, (72519/500000)⟩, ⟨129, true, (20661/200000)⟩, ⟨149, true, (5679/40000)⟩, ⟨234, true, (60433/500000)⟩, ⟨359, true, (24769/100000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 24, 27, 31, 33, 35, 40, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [48, 3], ⟨249, true, (91137/125000)⟩⟩, ⟨.polynomial 57, [67, 6, 20], ⟨14, true, (90887/250000)⟩⟩, ⟨.polynomial 58, [67, 64, 15], ⟨56, true, (77507/250000)⟩⟩, ⟨.polynomial 59, [8, 65, 46], ⟨16, true, (31151/100000)⟩⟩, ⟨.polynomial 60, [13, 61, 55], ⟨239, true, (319891/1000000)⟩⟩, ⟨.polynomial 61, [64, 9, 53], ⟨247, true, (335321/1000000)⟩⟩, ⟨.polynomial 4, [41, 63, 13], ⟨247, false, (551333/1000000)⟩⟩, ⟨.polynomial 4, [42, 1, 64], ⟨479, false, (224087/500000)⟩⟩]
def state26 : List Endpoint := [⟨479, false, (224087/500000)⟩, ⟨247, false, (551333/1000000)⟩, ⟨247, true, (335321/1000000)⟩, ⟨239, true, (319891/1000000)⟩, ⟨16, true, (31151/100000)⟩, ⟨56, true, (77507/250000)⟩, ⟨14, true, (90887/250000)⟩, ⟨249, true, (91137/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 62, [66, 65, 14], ⟨259, true, (320563/1000000)⟩⟩, ⟨.polynomial 84, [20, 62, 59], ⟨345, true, (279279/1000000)⟩⟩, ⟨.polynomial 63, [21, 18, 58], ⟨347, true, (304973/1000000)⟩⟩, ⟨.polynomial 64, [64, 23, 55], ⟨358, true, (77417/250000)⟩⟩, ⟨.polynomial 65, [64, 20, 55], ⟨136, true, (152347/500000)⟩⟩, ⟨.polynomial 66, [65, 64, 27], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 67, [27, 58, 56], ⟨578, true, (77507/250000)⟩⟩, ⟨.polynomial 10, [33, 35, 84, 14, 51], ⟨29, true, (7853/62500)⟩⟩]
def state27 : List Endpoint := [⟨29, true, (7853/62500)⟩, ⟨578, true, (77507/250000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨136, true, (152347/500000)⟩, ⟨358, true, (77417/250000)⟩, ⟨347, true, (304973/1000000)⟩, ⟨345, true, (279279/1000000)⟩, ⟨259, true, (320563/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [38, 73, 11, 10, 51], ⟨237, true, (27041/200000)⟩⟩, ⟨.polynomial 68, [78, 16, 12, 33, 50], ⟨234, true, (24793/200000)⟩⟩, ⟨.polynomial 69, [79, 41, 13, 6, 46], ⟨235, true, (179903/1000000)⟩⟩, ⟨.polynomial 15, [17, 78, 86, 79, 60], ⟨146, true, (142539/1000000)⟩⟩, ⟨.polynomial 75, [2, 0, 79, 76, 56], ⟨346, true, (23449/250000)⟩⟩, ⟨.polynomial 76, [80, 28, 20, 69, 14], ⟨469, true, (162147/1000000)⟩⟩, ⟨.polynomial 77, [12, 43, 78, 71, 53], ⟨145, true, (126209/1000000)⟩⟩, ⟨.polynomial 16, [13, 68, 77, 72, 50], ⟨359, true, (123887/500000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (123887/500000)⟩, ⟨145, true, (126209/1000000)⟩, ⟨469, true, (162147/1000000)⟩, ⟨346, true, (23449/250000)⟩, ⟨146, true, (142539/1000000)⟩, ⟨235, true, (179903/1000000)⟩, ⟨234, true, (24793/200000)⟩, ⟨237, true, (27041/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 19, [80, 69, 10, 1, 39], ⟨149, true, (142263/1000000)⟩⟩, ⟨.polynomial 78, [19, 39, 82, 44, 17], ⟨127, true, (116177/1000000)⟩⟩, ⟨.polynomial 71, [10, 1, 89, 25, 64], ⟨129, true, (51893/500000)⟩⟩, ⟨.polynomial 26, [7, 84, 70, 26, 75, 0, 44], ⟨147, true, (72791/500000)⟩⟩, ⟨.polynomial 27, [46, 81, 87, 96, 95, 9, 60], ⟨26, true, (28199/125000)⟩⟩, ⟨.polynomial 85, [47, 81, 27, 12, 98, 18, 65], ⟨37, true, (131909/1000000)⟩⟩, ⟨.polynomial 29, [12, 40, 29, 83, 25, 80, 61], ⟨256, true, (69409/500000)⟩⟩, ⟨.polynomial 80, [49, 45, 29, 88, 100, 38, 67], ⟨79, true, (58493/500000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (58493/500000)⟩, ⟨256, true, (69409/500000)⟩, ⟨37, true, (131909/1000000)⟩, ⟨26, true, (28199/125000)⟩, ⟨147, true, (72791/500000)⟩, ⟨129, true, (51893/500000)⟩, ⟨127, true, (116177/1000000)⟩, ⟨149, true, (142263/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [3, 99, 91], ⟨24, true, (51449/125000)⟩⟩, ⟨.polynomial 38, [99, 38, 5], ⟨14, true, (91023/250000)⟩⟩, ⟨.polynomial 42, [17, 91, 85], ⟨239, true, (64241/200000)⟩⟩, ⟨.polynomial 81, [94, 70, 13], ⟨269, false, (155337/250000)⟩⟩, ⟨.polynomial 82, [10, 40, 79], ⟨126, true, (179249/500000)⟩⟩, ⟨.polynomial 83, [16, 90, 87], ⟨345, true, (69949/250000)⟩⟩, ⟨.polynomial 49, [84, 31], ⟨248, true, (32159/250000)⟩⟩, ⟨.polynomial 50, [24, 69], ⟨357, true, (169403/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (169403/1000000)⟩, ⟨248, true, (32159/250000)⟩, ⟨345, true, (69949/250000)⟩, ⟨126, true, (179249/500000)⟩, ⟨269, false, (155337/250000)⟩, ⟨239, true, (64241/200000)⟩, ⟨14, true, (91023/250000)⟩, ⟨24, true, (51449/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [17], ⟨134, false, (873791/1000000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (180051/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [83, 101, 109, 13, 8, 102], ⟨146, true, (35653/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 3, 108, 13, 106, 29, 88], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [83, 95, 12, 14, 41, 97, 54], ⟨567, true, (999/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [82, 95, 14, 104, 106, 100, 33], ⟨368, true, (3867/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [82, 3, 9, 105, 28, 102], ⟨346, true, (46903/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [40, 95, 51, 106, 38, 96, 53], ⟨569, true, (34599/250000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (34599/250000)⟩, ⟨346, true, (46903/500000)⟩, ⟨368, true, (3867/31250)⟩, ⟨567, true, (999/8000)⟩, ⟨179, true, (4603/40000)⟩, ⟨146, true, (35653/250000)⟩, ⟨135, false, (180051/250000)⟩, ⟨134, false, (873791/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨569, true, (34599/250000)⟩, ⟨346, true, (46903/500000)⟩, ⟨368, true, (3867/31250)⟩, ⟨567, true, (999/8000)⟩, ⟨179, true, (4603/40000)⟩, ⟨135, false, (180051/250000)⟩, ⟨134, false, (873791/1000000)⟩, ⟨248, true, (32159/250000)⟩, ⟨269, false, (155337/250000)⟩, ⟨239, true, (64241/200000)⟩, ⟨24, true, (51449/125000)⟩, ⟨147, true, (72791/500000)⟩, ⟨129, true, (51893/500000)⟩, ⟨127, true, (116177/1000000)⟩, ⟨149, true, (142263/1000000)⟩, ⟨359, true, (123887/500000)⟩, ⟨145, true, (126209/1000000)⟩, ⟨469, true, (162147/1000000)⟩, ⟨235, true, (179903/1000000)⟩, ⟨234, true, (24793/200000)⟩, ⟨136, true, (152347/500000)⟩, ⟨259, true, (320563/1000000)⟩, ⟨247, true, (335321/1000000)⟩, ⟨16, true, (31151/100000)⟩, ⟨249, true, (91137/125000)⟩, ⟨236, true, (112069/1000000)⟩, ⟨157, true, (29241/250000)⟩, ⟨347, false, (630989/1000000)⟩, ⟨679, true, (64623/500000)⟩, ⟨267, true, (149321/1000000)⟩, ⟨479, true, (116081/500000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 6, 7, 9, 12, 13, 15, 20, 21, 22, 23, 24, 25, 26, 29, 30, 35, 39, 42, 44, 47, 48, 49, 50, 51, 52, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [42, 30, 64, 22, 19, 9], ⟨237, true, (34009/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 27, 14, 66, 26, 61, 21], ⟨367, true, (119201/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [35, 52, 31, 15, 26, 16, 19], ⟨479, true, (23289/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [36, 53, 32, 16, 24, 55, 3], ⟨579, true, (67559/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 32, 68, 33, 80, 27, 74], ⟨17, true, (25141/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 62, 65, 6, 4, 27, 70], ⟨267, true, (150191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [45, 63, 66, 7, 64, 3, 2], ⟨679, true, (129551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [34, 62, 5, 8, 68, 23, 33], ⟨156, true, (45117/250000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (45117/250000)⟩, ⟨679, true, (129551/1000000)⟩, ⟨267, true, (150191/1000000)⟩, ⟨17, true, (25141/200000)⟩, ⟨579, true, (67559/500000)⟩, ⟨479, true, (23289/100000)⟩, ⟨367, true, (119201/1000000)⟩, ⟨237, true, (34009/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [45, 59, 10, 68, 13, 44], ⟨136, false, (568931/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 59, 7, 68, 15, 40], ⟨347, false, (157631/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 60, 8, 69, 71, 2], ⟨157, true, (117113/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [43, 60, 62, 14, 29, 10, 79], ⟨236, true, (112663/1000000)⟩⟩, ⟨.polynomial 53, [67, 5], ⟨249, true, (729401/1000000)⟩⟩, ⟨.polynomial 57, [86, 8, 24], ⟨14, true, (364287/1000000)⟩⟩, ⟨.polynomial 58, [86, 83, 17], ⟨56, true, (2487/8000)⟩⟩, ⟨.polynomial 59, [10, 84, 65], ⟨16, true, (62341/200000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (62341/200000)⟩, ⟨56, true, (2487/8000)⟩, ⟨14, true, (364287/1000000)⟩, ⟨249, true, (729401/1000000)⟩, ⟨236, true, (112663/1000000)⟩, ⟨157, true, (117113/1000000)⟩, ⟨347, false, (157631/250000)⟩, ⟨136, false, (568931/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 60, [15, 80, 74], ⟨239, true, (80509/250000)⟩⟩, ⟨.polynomial 61, [83, 11, 72], ⟨247, true, (336191/1000000)⟩⟩, ⟨.polynomial 4, [60, 82, 15], ⟨247, false, (110121/200000)⟩⟩, ⟨.polynomial 4, [61, 1, 83], ⟨479, false, (55913/125000)⟩⟩, ⟨.polynomial 62, [85, 84, 16], ⟨259, true, (160559/500000)⟩⟩, ⟨.polynomial 84, [22, 81, 78], ⟨345, true, (139903/500000)⟩⟩, ⟨.polynomial 63, [23, 20, 77], ⟨347, true, (306007/1000000)⟩⟩, ⟨.polynomial 64, [83, 25, 74], ⟨358, true, (19359/62500)⟩⟩]
def state34 : List Endpoint := [⟨358, true, (19359/62500)⟩, ⟨347, true, (306007/1000000)⟩, ⟨345, true, (139903/500000)⟩, ⟨259, true, (160559/500000)⟩, ⟨479, false, (55913/125000)⟩, ⟨247, false, (110121/200000)⟩, ⟨247, true, (336191/1000000)⟩, ⟨239, true, (80509/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 65, [83, 22, 74], ⟨136, true, (305201/1000000)⟩⟩, ⟨.polynomial 66, [84, 83, 29], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 67, [29, 77, 75], ⟨578, true, (2487/8000)⟩⟩, ⟨.polynomial 10, [37, 39, 103, 14, 70], ⟨29, true, (126129/1000000)⟩⟩, ⟨.polynomial 74, [47, 92, 11, 10, 70], ⟨237, true, (68337/500000)⟩⟩, ⟨.polynomial 68, [97, 16, 12, 36, 69], ⟨234, true, (24931/200000)⟩⟩, ⟨.polynomial 69, [98, 45, 13, 6, 65], ⟨235, true, (180929/1000000)⟩⟩, ⟨.polynomial 15, [17, 97, 105, 98, 79], ⟨146, true, (71319/500000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (71319/500000)⟩, ⟨235, true, (180929/1000000)⟩, ⟨234, true, (24931/200000)⟩, ⟨237, true, (68337/500000)⟩, ⟨29, true, (126129/1000000)⟩, ⟨578, true, (2487/8000)⟩, ⟨139, true, (12043/40000)⟩, ⟨136, true, (305201/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [2, 0, 98, 95, 75], ⟨346, true, (46961/500000)⟩⟩, ⟨.polynomial 76, [99, 30, 20, 88, 14], ⟨469, true, (32507/200000)⟩⟩, ⟨.polynomial 77, [12, 48, 97, 90, 72], ⟨145, true, (63199/500000)⟩⟩, ⟨.polynomial 16, [13, 87, 96, 91, 69], ⟨359, true, (123967/500000)⟩⟩, ⟨.polynomial 19, [99, 88, 10, 1, 41], ⟨149, true, (28491/200000)⟩⟩, ⟨.polynomial 78, [19, 41, 101, 48, 17], ⟨127, true, (116757/1000000)⟩⟩, ⟨.polynomial 71, [10, 1, 108, 25, 83], ⟨129, true, (103933/1000000)⟩⟩, ⟨.polynomial 26, [7, 103, 89, 26, 94, 0, 47], ⟨147, true, (73039/500000)⟩⟩]
def state36 : List Endpoint := [⟨147, true, (73039/500000)⟩, ⟨129, true, (103933/1000000)⟩, ⟨127, true, (116757/1000000)⟩, ⟨149, true, (28491/200000)⟩, ⟨359, true, (123967/500000)⟩, ⟨145, true, (63199/500000)⟩, ⟨469, true, (32507/200000)⟩, ⟨346, true, (46961/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨147, true, (73039/500000)⟩, ⟨129, true, (103933/1000000)⟩, ⟨127, true, (116757/1000000)⟩, ⟨149, true, (28491/200000)⟩, ⟨359, true, (123967/500000)⟩, ⟨145, true, (63199/500000)⟩, ⟨469, true, (32507/200000)⟩, ⟨346, true, (46961/500000)⟩, ⟨235, true, (180929/1000000)⟩, ⟨234, true, (24931/200000)⟩, ⟨237, true, (68337/500000)⟩, ⟨578, true, (2487/8000)⟩, ⟨139, true, (12043/40000)⟩, ⟨136, true, (305201/1000000)⟩, ⟨358, true, (19359/62500)⟩, ⟨347, true, (306007/1000000)⟩, ⟨259, true, (160559/500000)⟩, ⟨247, false, (110121/200000)⟩, ⟨247, true, (336191/1000000)⟩, ⟨239, true, (80509/250000)⟩, ⟨16, true, (62341/200000)⟩, ⟨56, true, (2487/8000)⟩, ⟨14, true, (364287/1000000)⟩, ⟨249, true, (729401/1000000)⟩, ⟨236, true, (112663/1000000)⟩, ⟨157, true, (117113/1000000)⟩, ⟨347, false, (157631/250000)⟩, ⟨679, true, (129551/1000000)⟩, ⟨267, true, (150191/1000000)⟩, ⟨17, true, (25141/200000)⟩, ⟨579, true, (67559/500000)⟩, ⟨479, true, (23289/100000)⟩, ⟨569, true, (34599/250000)⟩, ⟨179, true, (4603/40000)⟩, ⟨24, true, (51449/125000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 40, 44, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [34, 64, 70, 79, 78, 8, 43], ⟨26, true, (3534/15625)⟩⟩, ⟨.polynomial 85, [35, 64, 23, 11, 81, 16, 48], ⟨37, true, (8309/62500)⟩⟩, ⟨.polynomial 29, [11, 34, 25, 66, 21, 63, 44], ⟨256, true, (139343/1000000)⟩⟩, ⟨.polynomial 80, [37, 36, 25, 71, 83, 34, 50], ⟨79, true, (117401/1000000)⟩⟩, ⟨.polynomial 35, [3, 82, 74], ⟨24, true, (25761/62500)⟩⟩, ⟨.polynomial 38, [82, 34, 5], ⟨14, true, (364783/1000000)⟩⟩, ⟨.polynomial 42, [16, 74, 68], ⟨239, true, (161337/500000)⟩⟩, ⟨.polynomial 43, [77, 4, 68], ⟨245, true, (325343/1000000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (325343/1000000)⟩, ⟨239, true, (161337/500000)⟩, ⟨14, true, (364783/1000000)⟩, ⟨24, true, (25761/62500)⟩, ⟨79, true, (117401/1000000)⟩, ⟨256, true, (139343/1000000)⟩, ⟨37, true, (8309/62500)⟩, ⟨26, true, (3534/15625)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [78, 54, 14], ⟨269, false, (3881/6250)⟩⟩, ⟨.polynomial 82, [11, 37, 63], ⟨126, true, (89987/250000)⟩⟩, ⟨.polynomial 83, [17, 74, 71], ⟨345, true, (139961/500000)⟩⟩, ⟨.polynomial 49, [68, 28], ⟨248, true, (25767/200000)⟩⟩, ⟨.polynomial 50, [23, 53], ⟨357, true, (33973/200000)⟩⟩, ⟨.polynomial 51, [18], ⟨134, false, (436801/500000)⟩⟩, ⟨.polynomial 52, [3], ⟨135, false, (360039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [67, 85, 93, 14, 9, 86], ⟨146, true, (28541/200000)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (28541/200000)⟩, ⟨135, false, (360039/500000)⟩, ⟨134, false, (436801/500000)⟩, ⟨357, true, (33973/200000)⟩, ⟨248, true, (25767/200000)⟩, ⟨345, true, (139961/500000)⟩, ⟨126, true, (89987/250000)⟩, ⟨269, false, (3881/6250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 3, 92, 14, 90, 28, 72], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [67, 79, 13, 15, 38, 81, 49], ⟨567, true, (125173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 79, 15, 88, 90, 84, 32], ⟨368, true, (61877/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [66, 3, 9, 89, 28, 86], ⟨346, true, (23483/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [37, 79, 48, 90, 36, 80, 50], ⟨569, true, (34661/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [67, 52, 89, 39, 30, 14], ⟨237, true, (4281/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [67, 47, 24, 91, 46, 86, 35], ⟨367, true, (119343/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [60, 77, 51, 25, 46, 26, 29], ⟨479, true, (233153/1000000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (233153/1000000)⟩, ⟨367, true, (119343/1000000)⟩, ⟨237, true, (4281/31250)⟩, ⟨569, true, (34661/250000)⟩, ⟨346, true, (23483/250000)⟩, ⟨368, true, (61877/500000)⟩, ⟨567, true, (125173/1000000)⟩, ⟨179, true, (115077/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [61, 78, 52, 26, 40, 80, 3], ⟨579, true, (16911/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 52, 93, 53, 105, 45, 99], ⟨17, true, (25151/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [69, 87, 90, 6, 4, 44, 95], ⟨267, true, (150557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [70, 88, 91, 7, 89, 3, 2], ⟨679, true, (2593/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [54, 87, 5, 8, 93, 33, 53], ⟨156, true, (180651/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [70, 84, 10, 93, 14, 69], ⟨136, false, (113771/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 84, 7, 93, 16, 65], ⟨347, false, (157591/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 85, 8, 94, 96, 2], ⟨157, true, (117159/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (117159/1000000)⟩, ⟨347, false, (157591/250000)⟩, ⟨136, false, (113771/200000)⟩, ⟨156, true, (180651/1000000)⟩, ⟨679, true, (2593/20000)⟩, ⟨267, true, (150557/1000000)⟩, ⟨17, true, (25151/200000)⟩, ⟨579, true, (16911/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨157, true, (117159/1000000)⟩, ⟨347, false, (157591/250000)⟩, ⟨679, true, (2593/20000)⟩, ⟨267, true, (150557/1000000)⟩, ⟨17, true, (25151/200000)⟩, ⟨579, true, (16911/125000)⟩, ⟨479, true, (233153/1000000)⟩, ⟨367, true, (119343/1000000)⟩, ⟨237, true, (4281/31250)⟩, ⟨569, true, (34661/250000)⟩, ⟨346, true, (23483/250000)⟩, ⟨368, true, (61877/500000)⟩, ⟨567, true, (125173/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨135, false, (360039/500000)⟩, ⟨248, true, (25767/200000)⟩, ⟨269, false, (3881/6250)⟩, ⟨245, true, (325343/1000000)⟩, ⟨24, true, (25761/62500)⟩, ⟨147, true, (73039/500000)⟩, ⟨129, true, (103933/1000000)⟩, ⟨149, true, (28491/200000)⟩, ⟨359, true, (123967/500000)⟩, ⟨235, true, (180929/1000000)⟩, ⟨234, true, (24931/200000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 24, 27, 32, 33, 35, 36, 40, 41, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [26, 42, 44, 12, 23, 8, 61], ⟨236, true, (112963/1000000)⟩⟩, ⟨.polynomial 53, [49, 3], ⟨249, true, (1459/2000)⟩⟩, ⟨.polynomial 57, [68, 6, 21], ⟨14, true, (364833/1000000)⟩⟩, ⟨.polynomial 58, [68, 65, 15], ⟨56, true, (311173/1000000)⟩⟩, ⟨.polynomial 59, [8, 66, 47], ⟨16, true, (62351/200000)⟩⟩, ⟨.polynomial 60, [13, 62, 56], ⟨239, true, (20187/62500)⟩⟩, ⟨.polynomial 61, [65, 9, 54], ⟨247, true, (336557/1000000)⟩⟩, ⟨.polynomial 4, [43, 64, 13], ⟨247, false, (275171/500000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (275171/500000)⟩, ⟨247, true, (336557/1000000)⟩, ⟨239, true, (20187/62500)⟩, ⟨16, true, (62351/200000)⟩, ⟨56, true, (311173/1000000)⟩, ⟨14, true, (364833/1000000)⟩, ⟨249, true, (1459/2000)⟩, ⟨236, true, (112963/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [44, 1, 65], ⟨479, false, (223469/500000)⟩⟩, ⟨.polynomial 62, [67, 66, 14], ⟨259, true, (40161/125000)⟩⟩, ⟨.polynomial 84, [20, 63, 60], ⟨345, true, (69983/250000)⟩⟩, ⟨.polynomial 63, [21, 18, 59], ⟨347, true, (12251/40000)⟩⟩, ⟨.polynomial 64, [65, 23, 56], ⟨358, true, (154877/500000)⟩⟩, ⟨.polynomial 65, [65, 20, 56], ⟨136, true, (305343/1000000)⟩⟩, ⟨.polynomial 66, [66, 65, 27], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 10, [33, 35, 84, 13, 52], ⟨29, true, (63139/500000)⟩⟩]
def state42 : List Endpoint := [⟨29, true, (63139/500000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨136, true, (305343/1000000)⟩, ⟨358, true, (154877/500000)⟩, ⟨347, true, (12251/40000)⟩, ⟨345, true, (69983/250000)⟩, ⟨259, true, (40161/125000)⟩, ⟨479, false, (223469/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [40, 73, 10, 9, 52], ⟨237, true, (137249/1000000)⟩⟩, ⟨.polynomial 68, [78, 15, 11, 32, 51], ⟨234, true, (124879/1000000)⟩⟩, ⟨.polynomial 69, [79, 40, 12, 5, 47], ⟨235, true, (11337/62500)⟩⟩, ⟨.polynomial 15, [16, 78, 86, 79, 60], ⟨146, true, (17839/125000)⟩⟩, ⟨.polynomial 75, [2, 0, 79, 76, 57], ⟨346, true, (93969/1000000)⟩⟩, ⟨.polynomial 86, [38, 42, 81, 70, 57], ⟨145, true, (126513/1000000)⟩⟩, ⟨.polynomial 76, [81, 28, 20, 70, 14], ⟨469, true, (81337/500000)⟩⟩, ⟨.polynomial 16, [12, 68, 77, 72, 51], ⟨359, true, (247973/1000000)⟩⟩]
def state43 : List Endpoint := [⟨359, true, (247973/1000000)⟩, ⟨469, true, (81337/500000)⟩, ⟨145, true, (126513/1000000)⟩, ⟨346, true, (93969/1000000)⟩, ⟨146, true, (17839/125000)⟩, ⟨235, true, (11337/62500)⟩, ⟨234, true, (124879/1000000)⟩, ⟨237, true, (137249/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [80, 69, 9, 2, 38], ⟨149, true, (142529/1000000)⟩⟩, ⟨.polynomial 78, [18, 38, 82, 44, 16], ⟨127, true, (29263/250000)⟩⟩, ⟨.polynomial 71, [10, 1, 89, 24, 65], ⟨129, true, (103981/1000000)⟩⟩, ⟨.polynomial 26, [7, 84, 70, 25, 75, 0, 43], ⟨147, true, (73101/500000)⟩⟩, ⟨.polynomial 27, [46, 81, 87, 96, 95, 9, 61], ⟨26, true, (113193/500000)⟩⟩, ⟨.polynomial 85, [47, 81, 26, 12, 98, 17, 66], ⟨37, true, (133359/1000000)⟩⟩, ⟨.polynomial 29, [12, 39, 28, 83, 24, 80, 62], ⟨256, true, (139537/1000000)⟩⟩, ⟨.polynomial 80, [49, 44, 28, 88, 100, 37, 68], ⟨79, true, (29391/250000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (29391/250000)⟩, ⟨256, true, (139537/1000000)⟩, ⟨37, true, (133359/1000000)⟩, ⟨26, true, (113193/500000)⟩, ⟨147, true, (73101/500000)⟩, ⟨129, true, (103981/1000000)⟩, ⟨127, true, (29263/250000)⟩, ⟨149, true, (142529/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [3, 99, 91], ⟨24, true, (206193/500000)⟩⟩, ⟨.polynomial 38, [99, 37, 5], ⟨14, true, (364957/1000000)⟩⟩, ⟨.polynomial 42, [17, 91, 85], ⟨239, true, (323249/1000000)⟩⟩, ⟨.polynomial 43, [94, 4, 85], ⟨245, true, (325537/1000000)⟩⟩, ⟨.polynomial 81, [95, 72, 13], ⟨269, false, (620821/1000000)⟩⟩, ⟨.polynomial 82, [11, 40, 80], ⟨126, true, (360609/1000000)⟩⟩, ⟨.polynomial 83, [17, 91, 88], ⟨345, true, (279969/1000000)⟩⟩, ⟨.polynomial 49, [85, 31], ⟨248, true, (64453/500000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (64453/500000)⟩, ⟨345, true, (279969/1000000)⟩, ⟨126, true, (360609/1000000)⟩, ⟨269, false, (620821/1000000)⟩, ⟨245, true, (325537/1000000)⟩, ⟨239, true, (323249/1000000)⟩, ⟨14, true, (364957/1000000)⟩, ⟨24, true, (206193/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [18], ⟨134, false, (873487/1000000)⟩⟩, ⟨.polynomial 52, [2], ⟨135, false, (720031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [83, 101, 109, 13, 8, 102], ⟨146, true, (17841/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [83, 94, 11, 13, 39, 96, 52], ⟨567, true, (125271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [82, 94, 13, 103, 105, 99, 31], ⟨368, true, (30939/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [82, 2, 7, 104, 27, 101], ⟨346, true, (93971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [38, 94, 49, 105, 36, 95, 51], ⟨569, true, (138723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [83, 53, 104, 40, 29, 12], ⟨237, true, (137371/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (137371/1000000)⟩, ⟨569, true, (138723/1000000)⟩, ⟨346, true, (93971/1000000)⟩, ⟨368, true, (30939/250000)⟩, ⟨567, true, (125271/1000000)⟩, ⟨146, true, (17841/125000)⟩, ⟨135, false, (720031/1000000)⟩, ⟨134, false, (873487/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨237, true, (137371/1000000)⟩, ⟨569, true, (138723/1000000)⟩, ⟨346, true, (93971/1000000)⟩, ⟨368, true, (30939/250000)⟩, ⟨567, true, (125271/1000000)⟩, ⟨135, false, (720031/1000000)⟩, ⟨134, false, (873487/1000000)⟩, ⟨248, true, (64453/500000)⟩, ⟨269, false, (620821/1000000)⟩, ⟨245, true, (325537/1000000)⟩, ⟨24, true, (206193/500000)⟩, ⟨147, true, (73101/500000)⟩, ⟨129, true, (103981/1000000)⟩, ⟨127, true, (29263/250000)⟩, ⟨149, true, (142529/1000000)⟩, ⟨359, true, (247973/1000000)⟩, ⟨469, true, (81337/500000)⟩, ⟨145, true, (126513/1000000)⟩, ⟨235, true, (11337/62500)⟩, ⟨234, true, (124879/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨136, true, (305343/1000000)⟩, ⟨259, true, (40161/125000)⟩, ⟨247, true, (336557/1000000)⟩, ⟨16, true, (62351/200000)⟩, ⟨249, true, (1459/2000)⟩, ⟨236, true, (112963/1000000)⟩, ⟨157, true, (117159/1000000)⟩, ⟨347, false, (157591/250000)⟩, ⟨679, true, (2593/20000)⟩, ⟨267, true, (150557/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 11, 12, 15, 20, 21, 22, 23, 24, 25, 26, 29, 30, 33, 34, 38, 41, 43, 46, 47, 48, 49, 50, 51, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [42, 27, 13, 63, 26, 59, 21], ⟨367, true, (59701/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [35, 50, 31, 14, 26, 15, 17], ⟨479, true, (233253/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [36, 51, 32, 15, 24, 53, 3], ⟨579, true, (2707/20000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [11, 32, 65, 33, 77, 27, 71], ⟨17, true, (125769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [44, 60, 63, 6, 4, 27, 67], ⟨267, true, (150707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [45, 61, 64, 7, 62, 3, 2], ⟨679, true, (64843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [34, 60, 5, 8, 66, 23, 33], ⟨156, true, (180721/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [45, 57, 10, 66, 12, 44], ⟨136, false, (568827/1000000)⟩⟩]
def state47 : List Endpoint := [⟨136, false, (568827/1000000)⟩, ⟨156, true, (180721/1000000)⟩, ⟨679, true, (64843/500000)⟩, ⟨267, true, (150707/1000000)⟩, ⟨17, true, (125769/1000000)⟩, ⟨579, true, (2707/20000)⟩, ⟨479, true, (233253/1000000)⟩, ⟨367, true, (59701/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 57, 7, 66, 14, 40], ⟨347, false, (315137/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 58, 8, 67, 69, 2], ⟨157, true, (14647/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [43, 58, 60, 14, 28, 10, 76], ⟨236, true, (11309/100000)⟩⟩, ⟨.polynomial 53, [65, 5], ⟨249, true, (11399/15625)⟩⟩, ⟨.polynomial 57, [83, 8, 23], ⟨14, true, (364971/1000000)⟩⟩, ⟨.polynomial 58, [83, 80, 17], ⟨56, true, (311271/1000000)⟩⟩, ⟨.polynomial 59, [10, 81, 63], ⟨16, true, (311769/1000000)⟩⟩, ⟨.polynomial 60, [15, 77, 72], ⟨239, true, (323371/1000000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (323371/1000000)⟩, ⟨16, true, (311769/1000000)⟩, ⟨56, true, (311271/1000000)⟩, ⟨14, true, (364971/1000000)⟩, ⟨249, true, (11399/15625)⟩, ⟨236, true, (11309/100000)⟩, ⟨157, true, (14647/125000)⟩, ⟨347, false, (315137/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [80, 11, 70], ⟨247, true, (336707/1000000)⟩⟩, ⟨.polynomial 4, [60, 79, 15], ⟨247, false, (275121/500000)⟩⟩, ⟨.polynomial 4, [61, 1, 80], ⟨479, false, (111697/250000)⟩⟩, ⟨.polynomial 62, [82, 81, 16], ⟨259, true, (6427/20000)⟩⟩, ⟨.polynomial 84, [22, 79, 76], ⟨345, true, (279971/1000000)⟩⟩, ⟨.polynomial 63, [23, 20, 75], ⟨347, true, (306373/1000000)⟩⟩, ⟨.polynomial 64, [81, 25, 72], ⟨358, true, (77439/250000)⟩⟩, ⟨.polynomial 65, [81, 22, 72], ⟨136, true, (152701/500000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (152701/500000)⟩, ⟨358, true, (77439/250000)⟩, ⟨347, true, (306373/1000000)⟩, ⟨345, true, (279971/1000000)⟩, ⟨259, true, (6427/20000)⟩, ⟨479, false, (111697/250000)⟩, ⟨247, false, (275121/500000)⟩, ⟨247, true, (336707/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [34, 36, 98, 12, 68], ⟨29, true, (126329/1000000)⟩⟩, ⟨.polynomial 74, [44, 87, 9, 8, 68], ⟨237, true, (137473/1000000)⟩⟩, ⟨.polynomial 68, [92, 14, 10, 33, 67], ⟨234, true, (24993/200000)⟩⟩, ⟨.polynomial 69, [93, 42, 11, 4, 63], ⟨235, true, (45393/250000)⟩⟩, ⟨.polynomial 15, [15, 92, 100, 93, 75], ⟨146, true, (14273/100000)⟩⟩, ⟨.polynomial 75, [2, 0, 93, 90, 73], ⟨346, true, (46993/500000)⟩⟩, ⟨.polynomial 86, [39, 44, 95, 85, 73], ⟨145, true, (31643/250000)⟩⟩, ⟨.polynomial 76, [95, 29, 19, 85, 13], ⟨469, true, (162727/1000000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (162727/1000000)⟩, ⟨145, true, (31643/250000)⟩, ⟨346, true, (46993/500000)⟩, ⟨146, true, (14273/100000)⟩, ⟨235, true, (45393/250000)⟩, ⟨234, true, (24993/200000)⟩, ⟨237, true, (137473/1000000)⟩, ⟨29, true, (126329/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [11, 83, 92, 87, 67], ⟨359, true, (49597/200000)⟩⟩, ⟨.polynomial 19, [94, 84, 53, 2, 38], ⟨149, true, (142563/1000000)⟩⟩, ⟨.polynomial 78, [17, 65, 96, 45, 15], ⟨127, true, (29289/250000)⟩⟩, ⟨.polynomial 71, [10, 1, 103, 23, 80], ⟨129, true, (103999/1000000)⟩⟩, ⟨.polynomial 26, [7, 98, 85, 24, 90, 0, 44], ⟨147, true, (73123/500000)⟩⟩, ⟨.polynomial 27, [47, 96, 101, 110, 109, 9, 77], ⟨26, true, (7077/31250)⟩⟩, ⟨.polynomial 85, [48, 96, 25, 12, 112, 16, 82], ⟨37, true, (133507/1000000)⟩⟩, ⟨.polynomial 29, [12, 40, 27, 98, 23, 95, 78], ⟨256, true, (13961/100000)⟩⟩]
def state51 : List Endpoint := [⟨256, true, (13961/100000)⟩, ⟨37, true, (133507/1000000)⟩, ⟨26, true, (7077/31250)⟩, ⟨147, true, (73123/500000)⟩, ⟨129, true, (103999/1000000)⟩, ⟨127, true, (29289/250000)⟩, ⟨149, true, (142563/1000000)⟩, ⟨359, true, (49597/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨256, true, (13961/100000)⟩, ⟨37, true, (133507/1000000)⟩, ⟨26, true, (7077/31250)⟩, ⟨147, true, (73123/500000)⟩, ⟨129, true, (103999/1000000)⟩, ⟨127, true, (29289/250000)⟩, ⟨149, true, (142563/1000000)⟩, ⟨359, true, (49597/200000)⟩, ⟨469, true, (162727/1000000)⟩, ⟨145, true, (31643/250000)⟩, ⟨346, true, (46993/500000)⟩, ⟨235, true, (45393/250000)⟩, ⟨234, true, (24993/200000)⟩, ⟨237, true, (137473/1000000)⟩, ⟨136, true, (152701/500000)⟩, ⟨358, true, (77439/250000)⟩, ⟨259, true, (6427/20000)⟩, ⟨247, false, (275121/500000)⟩, ⟨247, true, (336707/1000000)⟩, ⟨16, true, (311769/1000000)⟩, ⟨56, true, (311271/1000000)⟩, ⟨14, true, (364971/1000000)⟩, ⟨249, true, (11399/15625)⟩, ⟨236, true, (11309/100000)⟩, ⟨157, true, (14647/125000)⟩, ⟨347, false, (315137/500000)⟩, ⟨679, true, (64843/500000)⟩, ⟨267, true, (150707/1000000)⟩, ⟨579, true, (2707/20000)⟩, ⟨479, true, (233253/1000000)⟩, ⟨569, true, (138723/1000000)⟩, ⟨368, true, (30939/250000)⟩, ⟨24, true, (206193/500000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨346, false, (259381/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 38, 41, 43, 50, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [32, 34, 21, 65, 77, 29, 47], ⟨79, true, (117617/1000000)⟩⟩, ⟨.polynomial 35, [3, 76, 68], ⟨24, true, (25779/62500)⟩⟩, ⟨.polynomial 42, [15, 67, 62], ⟨239, true, (323473/1000000)⟩⟩, ⟨.polynomial 43, [70, 3, 62], ⟨245, true, (32561/100000)⟩⟩, ⟨.polynomial 81, [71, 50, 12], ⟨269, false, (19399/31250)⟩⟩, ⟨.polynomial 83, [15, 67, 64], ⟨345, true, (139993/500000)⟩⟩, ⟨.polynomial 49, [61, 23], ⟨248, true, (64467/500000)⟩⟩, ⟨.polynomial 51, [16], ⟨134, false, (218357/250000)⟩⟩]
def state52 : List Endpoint := [⟨134, false, (218357/250000)⟩, ⟨248, true, (64467/500000)⟩, ⟨345, true, (139993/500000)⟩, ⟨269, false, (19399/31250)⟩, ⟨245, true, (32561/100000)⟩, ⟨239, true, (323473/1000000)⟩, ⟨24, true, (25779/62500)⟩, ⟨79, true, (117617/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 52, [2], ⟨135, false, (360007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [58, 69, 8, 10, 29, 71, 39], ⟨567, true, (125303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [27, 67, 37, 77, 26, 68, 38], ⟨569, true, (2168/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [57, 40, 76, 29, 23, 8], ⟨237, true, (68761/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [57, 36, 17, 78, 35, 74, 26], ⟨367, true, (119427/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [50, 65, 40, 18, 35, 19, 21], ⟨479, true, (116647/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 66, 41, 19, 30, 68, 3], ⟨579, true, (33843/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [10, 41, 80, 42, 92, 34, 86], ⟨17, true, (62887/500000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (62887/500000)⟩, ⟨579, true, (33843/250000)⟩, ⟨479, true, (116647/500000)⟩, ⟨367, true, (119427/1000000)⟩, ⟨237, true, (68761/500000)⟩, ⟨569, true, (2168/15625)⟩, ⟨567, true, (125303/1000000)⟩, ⟨135, false, (360007/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 75, 78, 26, 4, 34, 82], ⟨267, true, (150767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [60, 76, 79, 27, 77, 3, 2], ⟨679, true, (1297/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [43, 75, 5, 28, 81, 27, 42], ⟨156, true, (11297/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [60, 72, 50, 81, 10, 59], ⟨136, false, (568817/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [0, 72, 7, 81, 12, 55], ⟨347, false, (63023/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 73, 8, 82, 84, 2], ⟨157, true, (117183/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [58, 73, 75, 12, 33, 10, 91], ⟨236, true, (5657/50000)⟩⟩, ⟨.polynomial 53, [80, 5], ⟨249, true, (14591/20000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (14591/20000)⟩, ⟨236, true, (5657/50000)⟩, ⟨157, true, (117183/1000000)⟩, ⟨347, false, (63023/100000)⟩, ⟨136, false, (568817/1000000)⟩, ⟨156, true, (11297/62500)⟩, ⟨679, true, (1297/10000)⟩, ⟨267, true, (150767/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [98, 8, 27], ⟨14, true, (18251/50000)⟩⟩, ⟨.polynomial 58, [98, 95, 15], ⟨56, true, (311303/1000000)⟩⟩, ⟨.polynomial 59, [10, 96, 78], ⟨16, true, (155887/500000)⟩⟩, ⟨.polynomial 60, [15, 92, 87], ⟨239, true, (161761/500000)⟩⟩, ⟨.polynomial 61, [95, 11, 85], ⟨247, true, (336767/1000000)⟩⟩, ⟨.polynomial 4, [75, 94, 15], ⟨247, false, (550201/1000000)⟩⟩, ⟨.polynomial 4, [76, 1, 95], ⟨479, false, (55841/125000)⟩⟩, ⟨.polynomial 62, [97, 96, 16], ⟨259, true, (80343/250000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (80343/250000)⟩, ⟨479, false, (55841/125000)⟩, ⟨247, false, (550201/1000000)⟩, ⟨247, true, (336767/1000000)⟩, ⟨239, true, (161761/500000)⟩, ⟨16, true, (155887/500000)⟩, ⟨56, true, (311303/1000000)⟩, ⟨14, true, (18251/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨259, true, (80343/250000)⟩, ⟨479, false, (55841/125000)⟩, ⟨247, false, (550201/1000000)⟩, ⟨247, true, (336767/1000000)⟩, ⟨239, true, (161761/500000)⟩, ⟨16, true, (155887/500000)⟩, ⟨56, true, (311303/1000000)⟩, ⟨14, true, (18251/50000)⟩, ⟨249, true, (14591/20000)⟩, ⟨236, true, (5657/50000)⟩, ⟨157, true, (117183/1000000)⟩, ⟨347, false, (63023/100000)⟩, ⟨679, true, (1297/10000)⟩, ⟨267, true, (150767/1000000)⟩, ⟨17, true, (62887/500000)⟩, ⟨579, true, (33843/250000)⟩, ⟨479, true, (116647/500000)⟩, ⟨367, true, (119427/1000000)⟩, ⟨569, true, (2168/15625)⟩, ⟨135, false, (360007/500000)⟩, ⟨248, true, (64467/500000)⟩, ⟨345, true, (139993/500000)⟩, ⟨269, false, (19399/31250)⟩, ⟨245, true, (32561/100000)⟩, ⟨24, true, (25779/62500)⟩, ⟨147, true, (73123/500000)⟩, ⟨129, true, (103999/1000000)⟩, ⟨149, true, (142563/1000000)⟩, ⟨359, true, (49597/200000)⟩, ⟨346, true, (46993/500000)⟩, ⟨234, true, (24993/200000)⟩, ⟨358, true, (77439/250000)⟩, ⟨368, true, (30939/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 28, 30, 35, 36, 38, 39, 42, 44, 47, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 63, [29, 17, 56], ⟨347, true, (306413/1000000)⟩⟩, ⟨.polynomial 65, [61, 18, 52], ⟨136, true, (305427/1000000)⟩⟩, ⟨.polynomial 10, [26, 28, 77, 10, 48], ⟨29, true, (31587/250000)⟩⟩, ⟨.polynomial 74, [33, 67, 7, 6, 48], ⟨237, true, (137563/1000000)⟩⟩, ⟨.polynomial 68, [72, 12, 8, 24, 47], ⟨234, true, (124999/1000000)⟩⟩, ⟨.polynomial 69, [73, 33, 9, 36, 43], ⟨235, true, (90821/500000)⟩⟩, ⟨.polynomial 15, [13, 72, 79, 73, 55], ⟨146, true, (142737/1000000)⟩⟩, ⟨.polynomial 75, [2, 0, 73, 70, 53], ⟨346, true, (11749/125000)⟩⟩]
def state56 : List Endpoint := [⟨346, true, (11749/125000)⟩, ⟨146, true, (142737/1000000)⟩, ⟨235, true, (90821/500000)⟩, ⟨234, true, (124999/1000000)⟩, ⟨237, true, (137563/1000000)⟩, ⟨29, true, (31587/250000)⟩, ⟨136, true, (305427/1000000)⟩, ⟨347, true, (306413/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 86, [31, 35, 75, 65, 53], ⟨145, true, (126597/1000000)⟩⟩, ⟨.polynomial 76, [75, 25, 17, 65, 11], ⟨469, true, (40687/250000)⟩⟩, ⟨.polynomial 16, [31, 63, 72, 67, 47], ⟨359, true, (247989/1000000)⟩⟩, ⟨.polynomial 19, [74, 64, 44, 2, 30], ⟨149, true, (142577/1000000)⟩⟩, ⟨.polynomial 78, [15, 46, 76, 37, 13], ⟨127, true, (29299/250000)⟩⟩, ⟨.polynomial 71, [10, 1, 83, 21, 60], ⟨129, true, (52003/500000)⟩⟩, ⟨.polynomial 26, [7, 78, 65, 22, 70, 0, 36], ⟨147, true, (73131/500000)⟩⟩, ⟨.polynomial 27, [39, 76, 81, 89, 88, 9, 57], ⟨26, true, (113247/500000)⟩⟩]
def state57 : List Endpoint := [⟨26, true, (113247/500000)⟩, ⟨147, true, (73131/500000)⟩, ⟨129, true, (52003/500000)⟩, ⟨127, true, (29299/250000)⟩, ⟨149, true, (142577/1000000)⟩, ⟨359, true, (247989/1000000)⟩, ⟨469, true, (40687/250000)⟩, ⟨145, true, (126597/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 85, [40, 76, 23, 12, 91, 15, 62], ⟨37, true, (33391/250000)⟩⟩, ⟨.polynomial 29, [12, 35, 25, 78, 21, 75, 58], ⟨256, true, (139639/1000000)⟩⟩, ⟨.polynomial 80, [42, 52, 25, 82, 93, 34, 64], ⟨79, true, (117637/1000000)⟩⟩, ⟨.polynomial 35, [3, 92, 85], ⟨24, true, (206247/500000)⟩⟩, ⟨.polynomial 38, [92, 34, 5], ⟨14, true, (91259/250000)⟩⟩, ⟨.polynomial 42, [17, 85, 80], ⟨239, true, (323563/1000000)⟩⟩, ⟨.polynomial 43, [88, 4, 80], ⟨245, true, (325639/1000000)⟩⟩, ⟨.polynomial 81, [89, 68, 13], ⟨269, false, (620747/1000000)⟩⟩]
def state58 : List Endpoint := [⟨269, false, (620747/1000000)⟩, ⟨245, true, (325639/1000000)⟩, ⟨239, true, (323563/1000000)⟩, ⟨14, true, (91259/250000)⟩, ⟨24, true, (206247/500000)⟩, ⟨79, true, (117637/1000000)⟩, ⟨256, true, (139639/1000000)⟩, ⟨37, true, (33391/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 83, [16, 85, 82], ⟨345, true, (34999/125000)⟩⟩, ⟨.polynomial 49, [79, 27], ⟨248, true, (25789/200000)⟩⟩, ⟨.polynomial 52, [1], ⟨135, false, (90001/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [76, 93, 100, 11, 6, 94], ⟨146, true, (142739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [76, 87, 9, 11, 34, 89, 46], ⟨567, true, (62657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [31, 85, 42, 95, 29, 86, 44], ⟨569, true, (138763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [75, 46, 94, 33, 25, 8], ⟨237, true, (68791/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [75, 41, 18, 96, 40, 92, 29], ⟨367, true, (119437/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (119437/1000000)⟩, ⟨237, true, (68791/500000)⟩, ⟨569, true, (138763/1000000)⟩, ⟨567, true, (62657/500000)⟩, ⟨146, true, (142739/1000000)⟩, ⟨135, false, (90001/125000)⟩, ⟨248, true, (25789/200000)⟩, ⟨345, true, (34999/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (119437/1000000)⟩, ⟨237, true, (68791/500000)⟩, ⟨569, true, (138763/1000000)⟩, ⟨567, true, (62657/500000)⟩, ⟨146, true, (142739/1000000)⟩, ⟨135, false, (90001/125000)⟩, ⟨248, true, (25789/200000)⟩, ⟨269, false, (620747/1000000)⟩, ⟨245, true, (325639/1000000)⟩, ⟨24, true, (206247/500000)⟩, ⟨147, true, (73131/500000)⟩, ⟨129, true, (52003/500000)⟩, ⟨127, true, (29299/250000)⟩, ⟨149, true, (142577/1000000)⟩, ⟨359, true, (247989/1000000)⟩, ⟨469, true, (40687/250000)⟩, ⟨145, true, (126597/1000000)⟩, ⟨346, true, (11749/125000)⟩, ⟨235, true, (90821/500000)⟩, ⟨234, true, (124999/1000000)⟩, ⟨259, true, (80343/250000)⟩, ⟨247, true, (336767/1000000)⟩, ⟨16, true, (155887/500000)⟩, ⟨249, true, (14591/20000)⟩, ⟨157, true, (117183/1000000)⟩, ⟨347, false, (63023/100000)⟩, ⟨679, true, (1297/10000)⟩, ⟨267, true, (150767/1000000)⟩, ⟨358, true, (77439/250000)⟩, ⟨368, true, (30939/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨578, false, (614559/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨389, false, (4258658373251/6275000000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨358, false, (23201/50000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 32, 35, 37, 40, 42, 43, 44, 45, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [33, 46, 27, 12, 23, 13, 15], ⟨479, true, (23331/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 47, 28, 13, 21, 49, 3], ⟨579, true, (6769/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 28, 61, 29, 72, 24, 67], ⟨17, true, (7861/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 56, 59, 20, 4, 24, 63], ⟨267, true, (150791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [42, 57, 60, 21, 58, 3, 2], ⟨679, true, (25941/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [30, 56, 5, 22, 62, 21, 29], ⟨156, true, (90383/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [42, 53, 35, 62, 11, 41], ⟨136, false, (568813/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 53, 7, 62, 64, 1], ⟨157, true, (58593/500000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (58593/500000)⟩, ⟨136, false, (568813/1000000)⟩, ⟨156, true, (90383/500000)⟩, ⟨679, true, (25941/200000)⟩, ⟨267, true, (150791/1000000)⟩, ⟨17, true, (7861/62500)⟩, ⟨579, true, (6769/50000)⟩, ⟨479, true, (23331/100000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [40, 53, 55, 11, 26, 9, 71], ⟨236, true, (2829/25000)⟩⟩, ⟨.polynomial 53, [60, 4], ⟨249, true, (145911/200000)⟩⟩, ⟨.polynomial 59, [7, 74, 56], ⟨16, true, (9743/31250)⟩⟩, ⟨.polynomial 60, [12, 70, 65], ⟨239, true, (161791/500000)⟩⟩, ⟨.polynomial 61, [73, 8, 63], ⟨247, true, (336791/1000000)⟩⟩, ⟨.polynomial 4, [54, 72, 12], ⟨247, false, (110037/200000)⟩⟩, ⟨.polynomial 4, [55, 1, 73], ⟨479, false, (27919/62500)⟩⟩, ⟨.polynomial 62, [75, 74, 13], ⟨259, true, (16069/50000)⟩⟩]
def state61 : List Endpoint := [⟨259, true, (16069/50000)⟩, ⟨479, false, (27919/62500)⟩, ⟨247, false, (110037/200000)⟩, ⟨247, true, (336791/1000000)⟩, ⟨239, true, (161791/500000)⟩, ⟨16, true, (9743/31250)⟩, ⟨249, true, (145911/200000)⟩, ⟨236, true, (2829/25000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 65, [71, 16, 62], ⟨136, true, (305437/1000000)⟩⟩, ⟨.polynomial 10, [26, 28, 87, 7, 59], ⟨29, true, (31589/250000)⟩⟩, ⟨.polynomial 74, [37, 77, 6, 5, 59], ⟨237, true, (68799/500000)⟩⟩, ⟨.polynomial 68, [82, 9, 7, 25, 58], ⟨234, true, (31253/250000)⟩⟩, ⟨.polynomial 69, [83, 34, 8, 48, 54], ⟨235, true, (18167/100000)⟩⟩, ⟨.polynomial 75, [1, 25, 82, 79, 63], ⟨346, true, (18799/200000)⟩⟩, ⟨.polynomial 86, [30, 35, 84, 74, 63], ⟨145, true, (126607/1000000)⟩⟩, ⟨.polynomial 76, [84, 22, 13, 74, 9], ⟨469, true, (40689/250000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (40689/250000)⟩, ⟨145, true, (126607/1000000)⟩, ⟨346, true, (18799/200000)⟩, ⟨235, true, (18167/100000)⟩, ⟨234, true, (31253/250000)⟩, ⟨237, true, (68799/500000)⟩, ⟨29, true, (31589/250000)⟩, ⟨136, true, (305437/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨469, true, (40689/250000)⟩, ⟨145, true, (126607/1000000)⟩, ⟨346, true, (18799/200000)⟩, ⟨235, true, (18167/100000)⟩, ⟨234, true, (31253/250000)⟩, ⟨237, true, (68799/500000)⟩, ⟨29, true, (31589/250000)⟩, ⟨136, true, (305437/1000000)⟩, ⟨259, true, (16069/50000)⟩, ⟨479, false, (27919/62500)⟩, ⟨247, false, (110037/200000)⟩, ⟨247, true, (336791/1000000)⟩, ⟨239, true, (161791/500000)⟩, ⟨16, true, (9743/31250)⟩, ⟨249, true, (145911/200000)⟩, ⟨236, true, (2829/25000)⟩, ⟨157, true, (58593/500000)⟩, ⟨679, true, (25941/200000)⟩, ⟨267, true, (150791/1000000)⟩, ⟨17, true, (7861/62500)⟩, ⟨579, true, (6769/50000)⟩, ⟨479, true, (23331/100000)⟩, ⟨569, true, (138763/1000000)⟩, ⟨146, true, (142739/1000000)⟩, ⟨135, false, (90001/125000)⟩, ⟨269, false, (620747/1000000)⟩, ⟨24, true, (206247/500000)⟩, ⟨147, true, (73131/500000)⟩, ⟨358, true, (77439/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 26, 28, 29, 31, 33, 34, 52, 54, 55, 57, 61, 62, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 19, [48, 40, 29, 1, 24], ⟨149, true, (71291/500000)⟩⟩, ⟨.polynomial 78, [12, 31, 50, 28, 10], ⟨127, true, (29303/250000)⟩⟩, ⟨.polynomial 71, [8, 1, 56, 16, 39], ⟨129, true, (13001/125000)⟩⟩, ⟨.polynomial 26, [26, 52, 42, 17, 46, 0, 28], ⟨147, true, (146269/1000000)⟩⟩, ⟨.polynomial 27, [30, 51, 55, 62, 61, 7, 37], ⟨26, true, (113253/500000)⟩⟩, ⟨.polynomial 29, [9, 27, 19, 52, 17, 50, 37], ⟨256, true, (2793/20000)⟩⟩, ⟨.polynomial 35, [1, 63, 57], ⟨24, true, (206253/500000)⟩⟩, ⟨.polynomial 38, [63, 26, 3], ⟨14, true, (73009/200000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (73009/200000)⟩, ⟨24, true, (206253/500000)⟩, ⟨256, true, (2793/20000)⟩, ⟨26, true, (113253/500000)⟩, ⟨147, true, (146269/1000000)⟩, ⟨129, true, (13001/125000)⟩, ⟨127, true, (29303/250000)⟩, ⟨149, true, (71291/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 42, [13, 57, 54], ⟨239, true, (161799/500000)⟩⟩, ⟨.polynomial 43, [60, 3, 54], ⟨245, true, (6513/20000)⟩⟩, ⟨.polynomial 81, [61, 45, 10], ⟨269, false, (620739/1000000)⟩⟩, ⟨.polynomial 83, [13, 58, 56], ⟨345, true, (55999/200000)⟩⟩, ⟨.polynomial 52, [0], ⟨135, false, (144001/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [51, 64, 70, 8, 5, 65], ⟨146, true, (7137/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [24, 57, 32, 65, 22, 58, 34], ⟨569, true, (138767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [50, 36, 64, 26, 19, 6], ⟨237, true, (68803/500000)⟩⟩]
def state64 : List Endpoint := [⟨237, true, (68803/500000)⟩, ⟨569, true, (138767/1000000)⟩, ⟨146, true, (7137/50000)⟩, ⟨135, false, (144001/200000)⟩, ⟨345, true, (55999/200000)⟩, ⟨269, false, (620739/1000000)⟩, ⟨245, true, (6513/20000)⟩, ⟨239, true, (161799/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [50, 32, 14, 66, 31, 63, 23], ⟨367, true, (119441/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [48, 56, 35, 15, 31, 16, 17], ⟨479, true, (58329/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [49, 57, 36, 16, 26, 58, 3], ⟨579, true, (135383/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [8, 36, 68, 37, 78, 32, 73], ⟨17, true, (125777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [53, 65, 67, 22, 4, 31, 70], ⟨267, true, (150801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [54, 66, 68, 23, 67, 3, 2], ⟨679, true, (129707/1000000)⟩⟩, ⟨.polynomial 53, [65, 0], ⟨249, true, (729557/1000000)⟩⟩, ⟨.polynomial 60, [7, 72, 69], ⟨239, true, (161803/500000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (161803/500000)⟩, ⟨249, true, (729557/1000000)⟩, ⟨679, true, (129707/1000000)⟩, ⟨267, true, (150801/1000000)⟩, ⟨17, true, (125777/1000000)⟩, ⟨579, true, (135383/1000000)⟩, ⟨479, true, (58329/250000)⟩, ⟨367, true, (119441/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨239, true, (161803/500000)⟩, ⟨249, true, (729557/1000000)⟩, ⟨267, true, (150801/1000000)⟩, ⟨17, true, (125777/1000000)⟩, ⟨367, true, (119441/1000000)⟩, ⟨146, true, (7137/50000)⟩, ⟨135, false, (144001/200000)⟩, ⟨269, false, (620739/1000000)⟩, ⟨245, true, (6513/20000)⟩, ⟨24, true, (206253/500000)⟩, ⟨129, true, (13001/125000)⟩, ⟨149, true, (71291/500000)⟩, ⟨346, true, (18799/200000)⟩, ⟨234, true, (31253/250000)⟩, ⟨358, true, (77439/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 3, 4, 7, 10, 11, 13, 14, 17, 21, 23, 26, 28, 52, 53, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [29, 2, 23], ⟨247, true, (336801/1000000)⟩⟩, ⟨.polynomial 63, [13, 5, 24], ⟨347, true, (76609/250000)⟩⟩, ⟨.polynomial 10, [11, 12, 38, 3, 19], ⟨29, true, (63179/500000)⟩⟩, ⟨.polynomial 74, [16, 31, 3, 2, 19], ⟨237, true, (34403/250000)⟩⟩, ⟨.polynomial 86, [12, 15, 34, 28, 20], ⟨145, true, (126611/1000000)⟩⟩, ⟨.polynomial 19, [32, 25, 20, 0, 11], ⟨149, true, (17823/125000)⟩⟩, ⟨.polynomial 71, [3, 0, 38, 7, 24], ⟨129, true, (104009/1000000)⟩⟩, ⟨.polynomial 26, [12, 35, 26, 8, 30, 0, 14], ⟨147, true, (146271/1000000)⟩⟩]
def state66 : List Endpoint := [⟨147, true, (146271/1000000)⟩, ⟨129, true, (104009/1000000)⟩, ⟨149, true, (17823/125000)⟩, ⟨145, true, (126611/1000000)⟩, ⟨237, true, (34403/250000)⟩, ⟨29, true, (63179/500000)⟩, ⟨347, true, (76609/250000)⟩, ⟨247, true, (336801/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 38, [42, 11, 0], ⟨14, true, (45631/125000)⟩⟩, ⟨.polynomial 42, [5, 37, 34], ⟨239, true, (80903/250000)⟩⟩]
def state67 : List Endpoint := [⟨239, true, (80903/250000)⟩, ⟨14, true, (45631/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-45631/125000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-80903/250000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-729557/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-77439/250000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-76609/250000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-146271/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (45631/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((45631/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (80903/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((80903/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (729557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((729557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (77439/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((77439/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (76609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((76609/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (146271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((146271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((68123/500000),(250327/500000)), ((127833/1000000),(495613/1000000)), ((110023/200000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((570953/1000000),(431877/500000)), ((637073/1000000),(864203/1000000)), ((329869/1000000),(681207/1000000)), ((110083/500000),(291563/500000)), ((318731/1000000),(354577/500000)), ((853829/1000000),1), ((68123/500000),(224909/500000)), ((127833/1000000),(97627/250000)), ((104481/125000),1)]

def box0 : Box := [((31/251),(511447/1000000)), ((31/251),(552883/1000000)), ((26799/50000),(823783/1000000)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((26799/50000),(220/251)), ((314469/500000),(220/251)), ((74769/250000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305799/1000000),(730243/1000000)), ((105717/125000),1), ((31/251),(463993/1000000)), ((31/251),(397653/1000000)), ((789973/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(28981/40000)⟩, ⟨0,11,false,(463993/1000000)⟩, ⟨1,0,false,(511447/1000000)⟩, ⟨2,1,false,(552883/1000000)⟩, ⟨3,12,false,(397653/1000000)⟩, ⟨3,13,true,(789973/1000000)⟩, ⟨4,2,false,(823783/1000000)⟩, ⟨4,10,true,(105717/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(511447/1000000)), ((31/251),(552883/1000000)), ((26799/50000),(823783/1000000)), ((536007/1000000),(220/251)), ((26799/50000),(220/251)), ((536007/1000000),(220/251)), ((31449/50000),(220/251)), ((149587/500000),(2293/3125)), ((43301/200000),(600467/1000000)), ((152907/500000),(45639/62500)), ((105717/125000),1), ((31/251),(463993/1000000)), ((31/251),(397653/1000000)), ((789973/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(536007/1000000)⟩, ⟨6,8,false,(620981/1000000)⟩, ⟨7,9,false,(45639/62500)⟩, ⟨8,9,true,(152907/500000)⟩, ⟨9,7,true,(149587/500000)⟩, ⟨10,6,true,(31449/50000)⟩, ⟨11,8,false,(600467/1000000)⟩, ⟨12,5,true,(536007/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((33201/250000),(511447/1000000)), ((25327/200000),(552883/1000000)), ((26799/50000),(823783/1000000)), ((536007/1000000),(823783/1000000)), ((26799/50000),(823783/1000000)), ((536007/1000000),(216799/250000)), ((31449/50000),(220/251)), ((149587/500000),(2293/3125)), ((43301/200000),(600467/1000000)), ((152907/500000),(45639/62500)), ((105717/125000),1), ((33201/250000),(463993/1000000)), ((25327/200000),(397653/1000000)), ((789973/1000000),1)]
def cutGroup2 : List Cut := [⟨13,4,false,(823783/1000000)⟩, ⟨14,0,true,(33201/250000)⟩, ⟨15,11,true,(33201/250000)⟩, ⟨16,3,false,(216799/250000)⟩, ⟨17,5,false,(216799/250000)⟩, ⟨18,12,true,(25327/200000)⟩, ⟨19,1,true,(25327/200000)⟩, ⟨20,3,false,(823783/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((667/5000),(125537/250000)), ((63369/500000),(21937/40000)), ((536007/1000000),(823783/1000000)), ((536007/1000000),(823783/1000000)), ((536007/1000000),(823783/1000000)), ((536007/1000000),(216799/250000)), ((31449/50000),(220/251)), ((149587/500000),(2293/3125)), ((43301/200000),(600467/1000000)), ((152907/500000),(45639/62500)), ((105717/125000),1), ((33201/250000),(455411/1000000)), ((63369/500000),(397653/1000000)), ((789973/1000000),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(536007/1000000)⟩, ⟨21,1,false,(21937/40000)⟩, ⟨22,2,true,(536007/1000000)⟩, ⟨23,0,true,(667/5000)⟩, ⟨24,1,true,(63369/500000)⟩, ⟨0,11,false,(455411/1000000)⟩, ⟨1,0,false,(125537/250000)⟩, ⟨25,12,true,(63369/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((667/5000),(125537/250000)), ((63369/500000),(500171/1000000)), ((536007/1000000),(32769/40000)), ((544073/1000000),(823783/1000000)), ((536007/1000000),(823783/1000000)), ((17629/31250),(216799/250000)), ((31449/50000),(220/251)), ((149587/500000),(2293/3125)), ((43301/200000),(600467/1000000)), ((152907/500000),(45639/62500)), ((845763/1000000),1), ((6671/50000),(455411/1000000)), ((63369/500000),(394841/1000000)), ((417719/500000),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(6671/50000)⟩, ⟨2,1,false,(500171/1000000)⟩, ⟨3,12,false,(394841/1000000)⟩, ⟨3,13,true,(417719/500000)⟩, ⟨27,5,true,(17629/31250)⟩, ⟨4,2,false,(32769/40000)⟩, ⟨4,10,true,(845763/1000000)⟩, ⟨5,3,true,(544073/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((667/5000),(125537/250000)), ((63369/500000),(500171/1000000)), ((536007/1000000),(32769/40000)), ((544073/1000000),(823783/1000000)), ((536007/1000000),(823783/1000000)), ((17629/31250),(43329/50000)), ((31449/50000),(865289/1000000)), ((149587/500000),(21483/31250)), ((43301/200000),(119173/200000)), ((19707/62500),(177761/250000)), ((845763/1000000),1), ((6671/50000),(455411/1000000)), ((63369/500000),(394841/1000000)), ((417719/500000),1)]
def cutGroup5 : List Cut := [⟨28,5,false,(43329/50000)⟩, ⟨29,6,false,(865289/1000000)⟩, ⟨30,8,false,(119173/200000)⟩, ⟨31,7,false,(344499/500000)⟩, ⟨32,9,false,(714669/1000000)⟩, ⟨7,9,false,(177761/250000)⟩, ⟨33,7,false,(21483/31250)⟩, ⟨8,9,true,(19707/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((67149/500000),(125537/250000)), ((63369/500000),(500171/1000000)), ((536007/1000000),(32769/40000)), ((544073/1000000),(823783/1000000)), ((536007/1000000),(32769/40000)), ((17629/31250),(432851/500000)), ((629007/1000000),(865289/1000000)), ((163137/500000),(21483/31250)), ((109869/500000),(148103/250000)), ((19707/62500),(177761/250000)), ((845763/1000000),1), ((67149/500000),(455411/1000000)), ((63369/500000),(394841/1000000)), ((417719/500000),1)]
def cutGroup6 : List Cut := [⟨9,7,true,(163137/500000)⟩, ⟨34,8,true,(109869/500000)⟩, ⟨10,6,true,(629007/1000000)⟩, ⟨11,8,false,(148103/250000)⟩, ⟨13,4,false,(32769/40000)⟩, ⟨14,0,true,(67149/500000)⟩, ⟨15,11,true,(67149/500000)⟩, ⟨17,5,false,(432851/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((67189/500000),(125537/250000)), ((63583/500000),(500171/1000000)), ((544073/1000000),(32769/40000)), ((544073/1000000),(32769/40000)), ((544073/1000000),(32769/40000)), ((17629/31250),(432851/500000)), ((629007/1000000),(865289/1000000)), ((163137/500000),(21483/31250)), ((109869/500000),(148103/250000)), ((19707/62500),(177761/250000)), ((845763/1000000),1), ((67149/500000),(224909/500000)), ((7947/62500),(394841/1000000)), ((417719/500000),1)]
def cutGroup7 : List Cut := [⟨18,12,true,(7947/62500)⟩, ⟨19,1,true,(7947/62500)⟩, ⟨20,3,false,(32769/40000)⟩, ⟨20,4,true,(544073/1000000)⟩, ⟨22,2,true,(544073/1000000)⟩, ⟨23,0,true,(67189/500000)⟩, ⟨24,1,true,(63583/500000)⟩, ⟨0,11,false,(224909/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((67189/500000),(250327/500000)), ((63583/500000),(495613/1000000)), ((544073/1000000),(809751/1000000)), ((544073/1000000),(32769/40000)), ((544073/1000000),(32769/40000)), ((570953/1000000),(432851/500000)), ((629007/1000000),(865289/1000000)), ((163137/500000),(21483/31250)), ((109869/500000),(148103/250000)), ((19707/62500),(177761/250000)), ((845763/1000000),1), ((134381/1000000),(224909/500000)), ((63583/500000),(97627/250000)), ((104481/125000),1)]
def cutGroup8 : List Cut := [⟨1,0,false,(250327/500000)⟩, ⟨25,12,true,(63583/500000)⟩, ⟨26,11,true,(134381/1000000)⟩, ⟨2,1,false,(495613/1000000)⟩, ⟨3,12,false,(97627/250000)⟩, ⟨3,13,true,(104481/125000)⟩, ⟨27,5,true,(570953/1000000)⟩, ⟨4,2,false,(809751/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((67189/500000),(250327/500000)), ((63583/500000),(495613/1000000)), ((544073/1000000),(809751/1000000)), ((110023/200000),(32769/40000)), ((544073/1000000),(32769/40000)), ((570953/1000000),(865619/1000000)), ((629007/1000000),(864203/1000000)), ((329869/1000000),(681207/1000000)), ((109869/500000),(148103/250000)), ((318731/1000000),(354577/500000)), ((853829/1000000),1), ((134381/1000000),(224909/500000)), ((63583/500000),(97627/250000)), ((104481/125000),1)]
def cutGroup9 : List Cut := [⟨4,10,true,(853829/1000000)⟩, ⟨5,3,true,(110023/200000)⟩, ⟨28,5,false,(865619/1000000)⟩, ⟨29,6,false,(864203/1000000)⟩, ⟨31,7,false,(681207/1000000)⟩, ⟨7,9,false,(354577/500000)⟩, ⟨8,9,true,(318731/1000000)⟩, ⟨9,7,true,(329869/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((68123/500000),(250327/500000)), ((63583/500000),(495613/1000000)), ((544073/1000000),(809751/1000000)), ((110023/200000),(32769/40000)), ((544073/1000000),(809751/1000000)), ((570953/1000000),(431877/500000)), ((637073/1000000),(864203/1000000)), ((329869/1000000),(681207/1000000)), ((110083/500000),(291563/500000)), ((318731/1000000),(354577/500000)), ((853829/1000000),1), ((68123/500000),(224909/500000)), ((127833/1000000),(97627/250000)), ((104481/125000),1)]
def cutGroup10 : List Cut := [⟨34,8,true,(110083/500000)⟩, ⟨10,6,true,(637073/1000000)⟩, ⟨11,8,false,(291563/500000)⟩, ⟨13,4,false,(809751/1000000)⟩, ⟨14,0,true,(68123/500000)⟩, ⟨15,11,true,(68123/500000)⟩, ⟨17,5,false,(431877/500000)⟩, ⟨18,12,true,(127833/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,1,true,(127833/1000000)⟩, ⟨20,3,false,(809751/1000000)⟩, ⟨20,4,true,(110023/200000)⟩, ⟨22,2,true,(110023/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-180659821207/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((37085342609/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-71517828119/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((17424145833/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((45343650983/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-244254376077/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((15990244187/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((11468613267/125000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-6116397573/40000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13299222201/500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((33011/1000000))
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
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((34382730833/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((75532432163/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((19593908871/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-9571299/160000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb16 := (Bracket.fact (7,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩]) ht15 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((63986333757/100000000000))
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

def seeds : List Endpoint := [⟨578, false, (638867148071/1000000000000)⟩, ⟨145, false, (222960295669/500000000000)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨139, false, (570382951421/1000000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨136, false, (646036955157/1000000000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨135, false, (809751/1000000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨258, false, (203658191657/250000000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨247, false, (116146308459/200000000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨239, false, (340959/500000)⟩, ⟨89, false, (431877/500000)⟩, ⟨58, false, (431877/500000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨48, false, (134701/200000)⟩, ⟨14, false, (181877/250000)⟩, ⟨45, false, (127215691013/200000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨38, false, (23634417693/50000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨34, false, (750945604847/1000000000000)⟩, ⟨12, false, (90140605601/250000000000)⟩, ⟨25, false, (163221861563/250000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (172021594287/500000000000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (754575693/7812500000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (58165392967/500000000000)⟩, ⟨36, true, (180659821207/1000000000000)⟩, ⟨35, true, (110023/200000)⟩, ⟨26, true, (111550056917/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (638867148071/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((638867148071/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (222960295669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((222960295669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (159958761169/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((159958761169/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (570382951421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((570382951421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (7950519967/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7950519967/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (646036955157/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((646036955157/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (89977/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((89977/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (809751/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((809751/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (395914135891/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((395914135891/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (166809227931/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((166809227931/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (89977/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((89977/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (872167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((872167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (203658191657/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((203658191657/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (191737738513/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((191737738513/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (872167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((872167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (116146308459/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((116146308459/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (856850634501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((856850634501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (63986333757/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((63986333757/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (340959/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((340959/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (431877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((431877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (431877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((431877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (810847884123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((810847884123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (134701/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((134701/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (181877/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((181877/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (127215691013/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((127215691013/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (376315409111/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((376315409111/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (23634417693/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((23634417693/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (809751/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((809751/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (750945604847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((750945604847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (90140605601/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((90140605601/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (163221861563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((163221861563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (653846491461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((653846491461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (172021594287/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-172021594287/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (33190772069/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-33190772069/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (110023/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-110023/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (754575693/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-754575693/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (58165392967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-58165392967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (180659821207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-180659821207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (110023/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-110023/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (111550056917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-111550056917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,7,8⟩
def clause : Clause := [[(1,[45, 78]), (-1,[47, 58]), (-1,[48, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,1,7,9⟩
def clause : Clause := [[(-1,[124, 279]), (-1,[247, 129]), (1,[249, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(-1,[135, 568]), (-1,[356, 158]), (1,[358, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(1,[135, 169]), (-1,[136, 159]), (-1,[139, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 3 7 9
def clause : Clause := [[(1,[237, 49]), (-1,[379, 24]), (-1,[279, 34]), (-1,[239, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 3 5 7 9
def clause : Clause := [[(1,[357, 89]), (-1,[579, 38]), (-1,[379, 58]), (-1,[359, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 2 4 6 7
def clause : Clause := [[(-1,[246, 357]), (-1,[467, 235]), (1,[267, 345]), (-1,[247, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (1,[578]), (-1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,7,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,7,8) 6
def clause : Clause := [[(1,[578]), (-1,[567]), (-1,[678]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,3,4,7,9⟩
def clause : Clause := [[(-1,[234, 279]), (1,[237, 249]), (-1,[239, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,7,2,3,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have h := p.upper_area.2
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 82, 68], ⟨24, true, (5951/20000)⟩⟩, ⟨.polynomial 1, [86, 83, 60], ⟨34, true, (366659/1000000)⟩⟩, ⟨.polynomial 2, [22, 81, 37], ⟨78, false, (245877/500000)⟩⟩, ⟨.polynomial 3, [19, 71, 49], ⟨126, false, (670851/1000000)⟩⟩, ⟨.polynomial 4, [18, 72, 46], ⟨269, false, (686167/1000000)⟩⟩, ⟨.polynomial 5, [95, 83, 94, 89, 32], ⟨28, true, (119787/1000000)⟩⟩, ⟨.polynomial 6, [4, 85, 92, 87, 30], ⟨37, true, (3351/25000)⟩⟩, ⟨.polynomial 7, [88, 85, 87, 86, 31], ⟨78, true, (7113/50000)⟩⟩]
def state0 : List Endpoint := [⟨78, true, (7113/50000)⟩, ⟨37, true, (3351/25000)⟩, ⟨28, true, (119787/1000000)⟩, ⟨269, false, (686167/1000000)⟩, ⟨126, false, (670851/1000000)⟩, ⟨78, false, (245877/500000)⟩, ⟨34, true, (366659/1000000)⟩, ⟨24, true, (5951/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [98, 77, 96, 80, 39], ⟨123, true, (111939/1000000)⟩⟩, ⟨.polynomial 9, [8, 72, 97, 75, 25], ⟨29, true, (21773/200000)⟩⟩, ⟨.polynomial 10, [79, 72, 77, 73, 24], ⟨127, true, (52449/500000)⟩⟩, ⟨.polynomial 11, [101, 66, 97, 82, 37], ⟨235, true, (261/1600)⟩⟩, ⟨.polynomial 12, [10, 68, 98, 71, 22], ⟨36, true, (37903/200000)⟩⟩, ⟨.polynomial 13, [4, 71, 84, 73, 17], ⟨234, true, (117841/1000000)⟩⟩, ⟨.polynomial 14, [97, 82, 96, 83, 45], ⟨146, true, (69197/500000)⟩⟩, ⟨.polynomial 15, [1, 0, 83, 75, 31], ⟨346, true, (94357/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (94357/1000000)⟩, ⟨146, true, (69197/500000)⟩, ⟨234, true, (117841/1000000)⟩, ⟨36, true, (37903/200000)⟩, ⟨235, true, (261/1600)⟩, ⟨127, true, (52449/500000)⟩, ⟨29, true, (21773/200000)⟩, ⟨123, true, (111939/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 55, 73, 63, 17], ⟨359, true, (172917/1000000)⟩⟩, ⟨.polynomial 17, [74, 54, 73, 57, 23], ⟨156, true, (184839/1000000)⟩⟩, ⟨.polynomial 18, [106, 63, 93, 87, 41], ⟨129, true, (20121/200000)⟩⟩, ⟨.polynomial 19, [79, 58, 71, 69, 26], ⟨149, true, (27377/200000)⟩⟩, ⟨.polynomial 20, [77, 53, 73, 2, 25], ⟨157, true, (529/5000)⟩⟩, ⟨.polynomial 21, [75, 60, 73, 3, 28], ⟨169, true, (95729/1000000)⟩⟩, ⟨.polynomial 22, [103, 57, 101, 63, 19], ⟨457, true, (13191/125000)⟩⟩, ⟨.polynomial 23, [17, 78, 101, 94, 35], ⟨38, true, (120253/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (120253/1000000)⟩, ⟨457, true, (13191/125000)⟩, ⟨169, true, (95729/1000000)⟩, ⟨157, true, (529/5000)⟩, ⟨149, true, (27377/200000)⟩, ⟨129, true, (20121/200000)⟩, ⟨156, true, (184839/1000000)⟩, ⟨359, true, (172917/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [102, 56, 16, 61, 24], ⟨68, true, (60867/500000)⟩⟩, ⟨.polynomial 25, [76, 24, 87, 23, 95, 106, 46], ⟨237, true, (108181/1000000)⟩⟩, ⟨.polynomial 26, [60, 2, 77, 104, 9, 18, 45], ⟨357, true, (116149/1000000)⟩⟩, ⟨.polynomial 27, [12, 89, 60, 93, 71, 8, 22], ⟨147, true, (63227/500000)⟩⟩, ⟨.polynomial 28, [27, 84, 96, 114, 110, 16, 38], ⟨26, true, (208949/1000000)⟩⟩, ⟨.polynomial 29, [97, 2, 73, 17, 96, 85, 39], ⟨267, true, (57703/500000)⟩⟩, ⟨.polynomial 30, [16, 66, 96, 86, 100, 79, 38], ⟨256, true, (64059/500000)⟩⟩, ⟨.polynomial 31, [98, 9, 93, 16, 97, 64, 27], ⟨479, true, (155207/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (155207/1000000)⟩, ⟨256, true, (64059/500000)⟩, ⟨267, true, (57703/500000)⟩, ⟨26, true, (208949/1000000)⟩, ⟨147, true, (63227/500000)⟩, ⟨357, true, (116149/1000000)⟩, ⟨237, true, (108181/1000000)⟩, ⟨68, true, (60867/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (155207/1000000)⟩, ⟨256, true, (64059/500000)⟩, ⟨267, true, (57703/500000)⟩, ⟨26, true, (208949/1000000)⟩, ⟨147, true, (63227/500000)⟩, ⟨237, true, (108181/1000000)⟩, ⟨68, true, (60867/500000)⟩, ⟨38, true, (120253/1000000)⟩, ⟨457, true, (13191/125000)⟩, ⟨157, true, (529/5000)⟩, ⟨149, true, (27377/200000)⟩, ⟨129, true, (20121/200000)⟩, ⟨359, true, (172917/1000000)⟩, ⟨346, true, (94357/1000000)⟩, ⟨234, true, (117841/1000000)⟩, ⟨36, true, (37903/200000)⟩, ⟨235, true, (261/1600)⟩, ⟨127, true, (52449/500000)⟩, ⟨29, true, (21773/200000)⟩, ⟨37, true, (3351/25000)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨139, false, (570382951421/1000000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨258, false, (203658191657/250000000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨247, false, (116146308459/200000000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨239, false, (340959/500000)⟩, ⟨89, false, (431877/500000)⟩, ⟨58, false, (431877/500000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨48, false, (134701/200000)⟩, ⟨14, false, (181877/250000)⟩, ⟨45, false, (127215691013/200000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨34, false, (750945604847/1000000000000)⟩, ⟨12, false, (90140605601/250000000000)⟩, ⟨25, false, (163221861563/250000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 25, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 73, 75, 76, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 118, 120, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [85, 47, 63, 77, 7, 51, 36], ⟨367, true, (51109/500000)⟩⟩, ⟨.polynomial 33, [11, 3, 12, 56, 73, 49, 33], ⟨679, true, (2617/25000)⟩⟩, ⟨.polynomial 34, [70, 50, 61, 1, 67, 57, 27], ⟨567, true, (28197/250000)⟩⟩, ⟨.polynomial 35, [66, 79, 84, 63, 10, 52, 45], ⟨789, true, (3139/25000)⟩⟩, ⟨.polynomial 36, [7, 88, 77], ⟨24, true, (394949/1000000)⟩⟩, ⟨.polynomial 37, [20, 89, 18], ⟨34, true, (47109/125000)⟩⟩, ⟨.polynomial 38, [89, 88, 14], ⟨45, true, (36441/125000)⟩⟩, ⟨.polynomial 39, [90, 86, 11], ⟨14, true, (156227/500000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (156227/500000)⟩, ⟨45, true, (36441/125000)⟩, ⟨34, true, (47109/125000)⟩, ⟨24, true, (394949/1000000)⟩, ⟨789, true, (3139/25000)⟩, ⟨567, true, (28197/250000)⟩, ⟨679, true, (2617/25000)⟩, ⟨367, true, (51109/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [92, 14, 62], ⟨48, true, (153867/500000)⟩⟩, ⟨.polynomial 41, [92, 85, 9], ⟨49, true, (341207/1000000)⟩⟩, ⟨.polynomial 42, [92, 87, 7], ⟨56, true, (74697/250000)⟩⟩, ⟨.polynomial 43, [16, 80, 71], ⟨239, true, (294181/1000000)⟩⟩, ⟨.polynomial 44, [85, 13, 70], ⟨245, true, (157059/500000)⟩⟩, ⟨.polynomial 45, [86, 15, 68], ⟨247, true, (150703/500000)⟩⟩, ⟨.polynomial 46, [31, 16, 62], ⟨126, true, (39163/125000)⟩⟩, ⟨.polynomial 47, [28, 79, 73], ⟨345, true, (280357/1000000)⟩⟩]
def state5 : List Endpoint := [⟨345, true, (280357/1000000)⟩, ⟨126, true, (39163/125000)⟩, ⟨247, true, (150703/500000)⟩, ⟨245, true, (157059/500000)⟩, ⟨239, true, (294181/1000000)⟩, ⟨56, true, (74697/250000)⟩, ⟨49, true, (341207/1000000)⟩, ⟨48, true, (153867/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [29, 15, 71], ⟨347, true, (11583/40000)⟩⟩, ⟨.polynomial 49, [79, 16, 65], ⟨136, true, (144109/500000)⟩⟩, ⟨.polynomial 50, [15, 68, 65], ⟨578, true, (74697/250000)⟩⟩, ⟨.polynomial 51, [14, 57], ⟨28, true, (134929/1000000)⟩⟩, ⟨.polynomial 52, [90, 65], ⟨59, true, (100939/1000000)⟩⟩, ⟨.polynomial 53, [13, 61], ⟨15, true, (118177/1000000)⟩⟩, ⟨.polynomial 54, [75, 53], ⟨248, true, (60309/500000)⟩⟩, ⟨.polynomial 55, [4, 46], ⟨357, true, (167389/1000000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (167389/1000000)⟩, ⟨248, true, (60309/500000)⟩, ⟨15, true, (118177/1000000)⟩, ⟨59, true, (100939/1000000)⟩, ⟨28, true, (134929/1000000)⟩, ⟨578, true, (74697/250000)⟩, ⟨136, true, (144109/500000)⟩, ⟨347, true, (11583/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [91], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 57, [9], ⟨135, false, (719643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [72, 99, 110, 29, 70, 65], ⟨16, false, (571839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [73, 100, 111, 30, 113, 59], ⟨126, false, (4799/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [74, 101, 112, 31, 46, 58], ⟨269, false, (608577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [75, 102, 113, 32, 21, 103], ⟨146, true, (143153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [76, 103, 114, 33, 20, 102], ⟨469, true, (73621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [77, 104, 115, 34, 10, 101, 87], ⟨569, true, (15073/125000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (15073/125000)⟩, ⟨469, true, (73621/500000)⟩, ⟨146, true, (143153/1000000)⟩, ⟨269, false, (608577/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨16, false, (571839/1000000)⟩, ⟨135, false, (719643/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 8, 114, 51, 110, 93, 84], ⟨179, true, (57181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [74, 93, 109, 52, 26, 17, 89], ⟨457, true, (70341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [75, 94, 110, 53, 23, 98, 2], ⟨567, true, (123341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,8, false⟩, [75, 1, 117, 118, 26, 116], ⟨78, true, (146461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [76, 2, 118, 119, 82, 69], ⟨247, false, (111241/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [77, 3, 119, 120, 80, 63], ⟨347, false, (298567/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 5,8, false⟩, [78, 4, 120, 121, 74, 95], ⟨578, false, (597581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 89, 45, 28, 126, 55, 114], ⟨236, true, (102883/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (102883/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨347, false, (298567/500000)⟩, ⟨247, false, (111241/200000)⟩, ⟨78, true, (146461/1000000)⟩, ⟨567, true, (123341/1000000)⟩, ⟨457, true, (70341/500000)⟩, ⟨179, true, (57181/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨236, true, (102883/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨347, false, (298567/500000)⟩, ⟨247, false, (111241/200000)⟩, ⟨78, true, (146461/1000000)⟩, ⟨567, true, (123341/1000000)⟩, ⟨179, true, (57181/500000)⟩, ⟨469, true, (73621/500000)⟩, ⟨146, true, (143153/1000000)⟩, ⟨269, false, (608577/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨16, false, (571839/1000000)⟩, ⟨135, false, (719643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (60309/500000)⟩, ⟨15, true, (118177/1000000)⟩, ⟨28, true, (134929/1000000)⟩, ⟨136, true, (144109/500000)⟩, ⟨347, true, (11583/40000)⟩, ⟨345, true, (280357/1000000)⟩, ⟨126, true, (39163/125000)⟩, ⟨247, true, (150703/500000)⟩, ⟨245, true, (157059/500000)⟩, ⟨239, true, (294181/1000000)⟩, ⟨49, true, (341207/1000000)⟩, ⟨34, true, (47109/125000)⟩, ⟨24, true, (394949/1000000)⟩, ⟨789, true, (3139/25000)⟩, ⟨679, true, (2617/25000)⟩, ⟨256, true, (64059/500000)⟩, ⟨267, true, (57703/500000)⟩, ⟨147, true, (63227/500000)⟩, ⟨157, true, (529/5000)⟩, ⟨149, true, (27377/200000)⟩, ⟨129, true, (20121/200000)⟩, ⟨359, true, (172917/1000000)⟩, ⟨234, true, (117841/1000000)⟩, ⟨235, true, (261/1600)⟩, ⟨127, true, (52449/500000)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨139, false, (570382951421/1000000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨258, false, (203658191657/250000000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨239, false, (340959/500000)⟩, ⟨89, false, (431877/500000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨45, false, (127215691013/200000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 38, 41, 42, 44, 49, 50, 51, 52, 54, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 80, 81, 82, 86, 87, 88, 90, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [11, 60, 84, 86, 24, 33, 7], ⟨479, true, (85899/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 28, 84, 5, 95, 83, 24], ⟨237, true, (15889/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [54, 71, 78, 0, 24, 21, 68], ⟨457, true, (148707/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [54, 70, 32, 83, 85, 77, 74], ⟨368, true, (120033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 12, 24, 84, 40, 79], ⟨346, true, (23753/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 36, 43, 26, 82, 71, 67], ⟨579, true, (120449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [9, 71, 36, 86, 83, 72, 0], ⟨569, true, (128689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [56, 6, 83, 28, 88, 41], ⟨127, true, (108769/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (108769/1000000)⟩, ⟨569, true, (128689/1000000)⟩, ⟨579, true, (120449/1000000)⟩, ⟨346, true, (23753/250000)⟩, ⟨368, true, (120033/1000000)⟩, ⟨457, true, (148707/1000000)⟩, ⟨237, true, (15889/125000)⟩, ⟨479, true, (85899/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [56, 40, 0, 86, 8, 80, 25], ⟨367, true, (23607/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [19, 69, 39, 1, 90, 17], ⟨147, true, (33387/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [20, 70, 40, 2, 89, 43, 17], ⟨479, true, (225133/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [21, 71, 41, 3, 88, 73, 4], ⟨579, true, (128307/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [21, 40, 88, 42, 105, 99, 97], ⟨17, true, (121423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [58, 80, 85, 8, 38, 105], ⟨36, true, (97043/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [59, 81, 86, 9, 12, 35, 92], ⟨267, true, (143133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [60, 82, 87, 10, 84, 4, 3], ⟨679, true, (127771/1000000)⟩⟩]
def state10 : List Endpoint := [⟨679, true, (127771/1000000)⟩, ⟨267, true, (143133/1000000)⟩, ⟨36, true, (97043/500000)⟩, ⟨17, true, (121423/1000000)⟩, ⟨579, true, (128307/1000000)⟩, ⟨479, true, (225133/1000000)⟩, ⟨147, true, (33387/250000)⟩, ⟨367, true, (23607/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨679, true, (127771/1000000)⟩, ⟨267, true, (143133/1000000)⟩, ⟨36, true, (97043/500000)⟩, ⟨17, true, (121423/1000000)⟩, ⟨579, true, (128307/1000000)⟩, ⟨479, true, (225133/1000000)⟩, ⟨147, true, (33387/250000)⟩, ⟨367, true, (23607/200000)⟩, ⟨569, true, (128689/1000000)⟩, ⟨346, true, (23753/250000)⟩, ⟨368, true, (120033/1000000)⟩, ⟨457, true, (148707/1000000)⟩, ⟨237, true, (15889/125000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨347, false, (298567/500000)⟩, ⟨567, true, (123341/1000000)⟩, ⟨179, true, (57181/500000)⟩, ⟨146, true, (143153/1000000)⟩, ⟨269, false, (608577/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨135, false, (719643/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨248, true, (60309/500000)⟩, ⟨15, true, (118177/1000000)⟩, ⟨28, true, (134929/1000000)⟩, ⟨347, true, (11583/40000)⟩, ⟨24, true, (394949/1000000)⟩, ⟨129, true, (20121/200000)⟩, ⟨359, true, (172917/1000000)⟩, ⟨235, true, (261/1600)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨139, false, (570382951421/1000000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨258, false, (203658191657/250000000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨89, false, (431877/500000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨45, false, (127215691013/200000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 17, 18, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 34, 42, 50, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 96, 97, 98, 100, 101, 104, 105, 106, 107, 108, 109, 110] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [35, 6, 60, 25, 36, 21], ⟨457, false, (69953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 7, 61, 26, 63, 59], ⟨157, true, (106589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 57, 9, 11, 64, 60, 0], ⟨156, true, (937/5000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [36, 54, 13, 64, 23, 35], ⟨136, false, (553597/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [0, 54, 11, 64, 68, 21], ⟨147, true, (28127/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [1, 55, 12, 65, 67, 2], ⟨157, true, (15487/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [19, 55, 57, 21, 35, 18, 75], ⟨236, true, (54611/500000)⟩⟩, ⟨.polynomial 58, [62, 7], ⟨249, true, (727621/1000000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (727621/1000000)⟩, ⟨236, true, (54611/500000)⟩, ⟨157, true, (15487/125000)⟩, ⟨147, true, (28127/200000)⟩, ⟨136, false, (553597/1000000)⟩, ⟨156, true, (937/5000)⟩, ⟨157, true, (106589/1000000)⟩, ⟨457, false, (69953/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [10, 83, 17], ⟨34, true, (191049/500000)⟩⟩, ⟨.polynomial 59, [83, 82, 20], ⟨45, true, (334707/1000000)⟩⟩, ⟨.polynomial 60, [84, 13, 5], ⟨14, true, (177529/500000)⟩⟩, ⟨.polynomial 61, [84, 81, 26], ⟨56, true, (309341/1000000)⟩⟩, ⟨.polynomial 62, [15, 82, 62], ⟨16, true, (307423/1000000)⟩⟩, ⟨.polynomial 63, [25, 78, 72], ⟨239, true, (39139/125000)⟩⟩, ⟨.polynomial 64, [81, 15, 69], ⟨247, true, (329133/1000000)⟩⟩, ⟨.polynomial 65, [55, 80, 20], ⟨247, false, (277017/500000)⟩⟩]
def state12 : List Endpoint := [⟨247, false, (277017/500000)⟩, ⟨247, true, (329133/1000000)⟩, ⟨239, true, (39139/125000)⟩, ⟨16, true, (307423/1000000)⟩, ⟨56, true, (309341/1000000)⟩, ⟨14, true, (177529/500000)⟩, ⟨45, true, (334707/1000000)⟩, ⟨34, true, (191049/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [56, 1, 81], ⟨479, false, (225017/500000)⟩⟩, ⟨.polynomial 66, [83, 82, 21], ⟨259, true, (314307/1000000)⟩⟩, ⟨.polynomial 67, [27, 79, 75], ⟨345, true, (70253/250000)⟩⟩, ⟨.polynomial 68, [28, 26, 74], ⟨347, true, (306047/1000000)⟩⟩, ⟨.polynomial 69, [81, 30, 71], ⟨358, true, (306033/1000000)⟩⟩, ⟨.polynomial 70, [81, 28, 71], ⟨136, true, (60807/200000)⟩⟩, ⟨.polynomial 71, [82, 81, 38], ⟨139, true, (150181/500000)⟩⟩, ⟨.polynomial 72, [38, 74, 72], ⟨578, true, (309341/1000000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (309341/1000000)⟩, ⟨139, true, (150181/500000)⟩, ⟨136, true, (60807/200000)⟩, ⟨358, true, (306033/1000000)⟩, ⟨347, true, (306047/1000000)⟩, ⟨345, true, (70253/250000)⟩, ⟨259, true, (314307/1000000)⟩, ⟨479, false, (225017/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [15, 97, 100, 98, 69], ⟨37, true, (136297/1000000)⟩⟩, ⟨.polynomial 9, [51, 52, 102, 17, 66], ⟨29, true, (25069/200000)⟩⟩, ⟨.polynomial 73, [95, 18, 12, 48, 63], ⟨234, true, (120889/1000000)⟩⟩, ⟨.polynomial 74, [96, 55, 13, 6, 57], ⟨235, true, (87447/500000)⟩⟩, ⟨.polynomial 14, [17, 95, 103, 96, 76], ⟨146, true, (37303/250000)⟩⟩, ⟨.polynomial 15, [2, 0, 96, 93, 70], ⟨346, true, (12047/125000)⟩⟩, ⟨.polynomial 75, [20, 82, 53, 86, 51], ⟨59, true, (137641/1000000)⟩⟩, ⟨.polynomial 16, [12, 83, 93, 87, 52], ⟨359, true, (252597/1000000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (252597/1000000)⟩, ⟨59, true, (137641/1000000)⟩, ⟨346, true, (12047/125000)⟩, ⟨146, true, (37303/250000)⟩, ⟨235, true, (87447/500000)⟩, ⟨234, true, (120889/1000000)⟩, ⟨29, true, (25069/200000)⟩, ⟨37, true, (136297/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [96, 84, 9, 90, 52], ⟨149, true, (158951/1000000)⟩⟩, ⟨.polynomial 76, [97, 83, 93, 4, 29], ⟨147, true, (141653/1000000)⟩⟩, ⟨.polynomial 22, [108, 10, 107, 87, 33], ⟨78, true, (31287/200000)⟩⟩, ⟨.polynomial 77, [20, 94, 100, 15, 18], ⟨237, true, (6563/50000)⟩⟩, ⟨.polynomial 78, [21, 52, 101, 2, 19], ⟨127, true, (112911/1000000)⟩⟩, ⟨.polynomial 23, [61, 16, 109, 106, 75], ⟨38, true, (129917/1000000)⟩⟩, ⟨.polynomial 79, [12, 5, 109, 30, 82], ⟨129, true, (4321/40000)⟩⟩, ⟨.polynomial 27, [10, 104, 89, 31, 94, 0, 57], ⟨147, true, (150501/1000000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (150501/1000000)⟩, ⟨129, true, (4321/40000)⟩, ⟨38, true, (129917/1000000)⟩, ⟨127, true, (112911/1000000)⟩, ⟨237, true, (6563/50000)⟩, ⟨78, true, (31287/200000)⟩, ⟨147, true, (141653/1000000)⟩, ⟨149, true, (158951/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [66, 101, 107, 116, 115, 12, 76], ⟨26, true, (231517/1000000)⟩⟩, ⟨.polynomial 30, [14, 49, 33, 102, 27, 98, 75], ⟨256, true, (3547/25000)⟩⟩, ⟨.polynomial 80, [68, 58, 31, 107, 119, 47, 83], ⟨79, true, (23137/200000)⟩⟩, ⟨.polynomial 35, [22, 0, 115, 102, 5, 47, 90], ⟨789, true, (144013/1000000)⟩⟩, ⟨.polynomial 36, [3, 119, 111], ⟨24, true, (417517/1000000)⟩⟩, ⟨.polynomial 39, [119, 48, 5], ⟨14, true, (91231/250000)⟩⟩, ⟨.polynomial 41, [120, 3, 51], ⟨49, true, (216909/500000)⟩⟩, ⟨.polynomial 43, [11, 112, 106], ⟨239, true, (15863/50000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (15863/50000)⟩, ⟨49, true, (216909/500000)⟩, ⟨14, true, (91231/250000)⟩, ⟨24, true, (417517/1000000)⟩, ⟨789, true, (144013/1000000)⟩, ⟨79, true, (23137/200000)⟩, ⟨256, true, (3547/25000)⟩, ⟨26, true, (231517/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨239, true, (15863/50000)⟩, ⟨49, true, (216909/500000)⟩, ⟨14, true, (91231/250000)⟩, ⟨24, true, (417517/1000000)⟩, ⟨789, true, (144013/1000000)⟩, ⟨79, true, (23137/200000)⟩, ⟨256, true, (3547/25000)⟩, ⟨26, true, (231517/1000000)⟩, ⟨147, true, (150501/1000000)⟩, ⟨129, true, (4321/40000)⟩, ⟨127, true, (112911/1000000)⟩, ⟨78, true, (31287/200000)⟩, ⟨149, true, (158951/1000000)⟩, ⟨359, true, (252597/1000000)⟩, ⟨59, true, (137641/1000000)⟩, ⟨346, true, (12047/125000)⟩, ⟨235, true, (87447/500000)⟩, ⟨234, true, (120889/1000000)⟩, ⟨29, true, (25069/200000)⟩, ⟨37, true, (136297/1000000)⟩, ⟨578, true, (309341/1000000)⟩, ⟨139, true, (150181/500000)⟩, ⟨136, true, (60807/200000)⟩, ⟨358, true, (306033/1000000)⟩, ⟨259, true, (314307/1000000)⟩, ⟨247, false, (277017/500000)⟩, ⟨247, true, (329133/1000000)⟩, ⟨16, true, (307423/1000000)⟩, ⟨56, true, (309341/1000000)⟩, ⟨45, true, (334707/1000000)⟩, ⟨249, true, (727621/1000000)⟩, ⟨236, true, (54611/500000)⟩, ⟨157, true, (15487/125000)⟩, ⟨679, true, (127771/1000000)⟩, ⟨267, true, (143133/1000000)⟩, ⟨479, true, (225133/1000000)⟩, ⟨367, true, (23607/200000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨139, false, (570382951421/1000000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨89, false, (431877/500000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 35, 36, 38, 40, 41, 42, 48, 49, 53, 55, 61, 67, 69, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [75, 6, 65], ⟨245, true, (8197/25000)⟩⟩, ⟨.polynomial 46, [11, 35, 59], ⟨126, true, (87261/250000)⟩⟩, ⟨.polynomial 47, [17, 71, 67], ⟨345, true, (35297/125000)⟩⟩, ⟨.polynomial 81, [48, 71, 11], ⟨347, false, (295273/500000)⟩⟩, ⟨.polynomial 48, [19, 40, 67], ⟨347, true, (307411/1000000)⟩⟩, ⟨.polynomial 82, [5, 46], ⟨123, true, (8773/62500)⟩⟩, ⟨.polynomial 54, [67, 31], ⟨248, true, (127899/1000000)⟩⟩, ⟨.polynomial 55, [27, 50], ⟨357, true, (86651/500000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (86651/500000)⟩, ⟨248, true, (127899/1000000)⟩, ⟨123, true, (8773/62500)⟩, ⟨347, true, (307411/1000000)⟩, ⟨347, false, (295273/500000)⟩, ⟨345, true, (35297/125000)⟩, ⟨126, true, (87261/250000)⟩, ⟨245, true, (8197/25000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [5], ⟨135, false, (89703/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [65, 84, 92, 16, 27, 58], ⟨269, false, (606233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [66, 85, 93, 17, 39, 9], ⟨456, true, (94243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [67, 86, 94, 18, 13, 87], ⟨146, true, (18827/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [68, 87, 95, 19, 13, 42], ⟨469, true, (165197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [69, 88, 96, 20, 27, 37, 77], ⟨569, true, (130827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 6, 95, 33, 93, 35, 74], ⟨179, true, (23363/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [69, 82, 20, 34, 44, 12, 79], ⟨457, true, (6079/40000)⟩⟩]
def state18 : List Endpoint := [⟨457, true, (6079/40000)⟩, ⟨179, true, (23363/200000)⟩, ⟨569, true, (130827/1000000)⟩, ⟨469, true, (165197/1000000)⟩, ⟨146, true, (18827/125000)⟩, ⟨456, true, (94243/1000000)⟩, ⟨269, false, (606233/1000000)⟩, ⟨135, false, (89703/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [70, 83, 21, 35, 44, 85, 2], ⟨567, true, (63291/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 21, 22, 28, 103, 94, 17], ⟨237, true, (26723/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [69, 7, 24, 93, 95, 89, 41], ⟨368, true, (61981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [69, 7, 17, 94, 36, 91], ⟨346, true, (48287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [70, 28, 30, 46, 44, 84, 80], ⟨579, true, (131871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [46, 84, 55, 96, 45, 85, 0], ⟨569, true, (136673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [71, 57, 95, 48, 98, 31], ⟨127, true, (114767/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [71, 55, 0, 97, 54, 92, 45], ⟨367, true, (12121/100000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (12121/100000)⟩, ⟨127, true, (114767/1000000)⟩, ⟨569, true, (136673/1000000)⟩, ⟨579, true, (131871/1000000)⟩, ⟨346, true, (48287/500000)⟩, ⟨368, true, (61981/500000)⟩, ⟨237, true, (26723/200000)⟩, ⟨567, true, (63291/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨367, true, (12121/100000)⟩, ⟨127, true, (114767/1000000)⟩, ⟨569, true, (136673/1000000)⟩, ⟨346, true, (48287/500000)⟩, ⟨368, true, (61981/500000)⟩, ⟨237, true, (26723/200000)⟩, ⟨567, true, (63291/500000)⟩, ⟨457, true, (6079/40000)⟩, ⟨179, true, (23363/200000)⟩, ⟨469, true, (165197/1000000)⟩, ⟨456, true, (94243/1000000)⟩, ⟨269, false, (606233/1000000)⟩, ⟨135, false, (89703/125000)⟩, ⟨248, true, (127899/1000000)⟩, ⟨123, true, (8773/62500)⟩, ⟨347, true, (307411/1000000)⟩, ⟨347, false, (295273/500000)⟩, ⟨24, true, (417517/1000000)⟩, ⟨256, true, (3547/25000)⟩, ⟨147, true, (150501/1000000)⟩, ⟨129, true, (4321/40000)⟩, ⟨149, true, (158951/1000000)⟩, ⟨359, true, (252597/1000000)⟩, ⟨235, true, (87447/500000)⟩, ⟨234, true, (120889/1000000)⟩, ⟨259, true, (314307/1000000)⟩, ⟨247, true, (329133/1000000)⟩, ⟨16, true, (307423/1000000)⟩, ⟨249, true, (727621/1000000)⟩, ⟨157, true, (15487/125000)⟩, ⟨679, true, (127771/1000000)⟩, ⟨267, true, (143133/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 27, 30, 32, 33, 36, 37, 40, 41, 48, 50, 51, 54, 56, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [33, 51, 31, 1, 28, 21, 9], ⟨479, true, (62077/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [34, 52, 32, 2, 26, 54, 3], ⟨579, true, (27133/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [13, 32, 67, 33, 79, 29, 73], ⟨17, true, (125893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [43, 13, 64, 6, 8, 29, 69], ⟨267, true, (150321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [44, 14, 65, 7, 63, 3, 2], ⟨679, true, (134263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 24, 65, 20, 83, 22, 82], ⟨27, true, (25837/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [22, 62, 6, 9, 68, 64, 35], ⟨156, true, (199649/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [44, 59, 11, 68, 19, 43], ⟨136, false, (552413/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, false, (552413/1000000)⟩, ⟨156, true, (199649/1000000)⟩, ⟨27, true, (25837/200000)⟩, ⟨679, true, (134263/1000000)⟩, ⟨267, true, (150321/1000000)⟩, ⟨17, true, (125893/1000000)⟩, ⟨579, true, (27133/200000)⟩, ⟨479, true, (62077/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 59, 8, 68, 70, 1], ⟨157, true, (7889/62500)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [41, 59, 61, 15, 32, 14, 78], ⟨236, true, (22413/200000)⟩⟩, ⟨.polynomial 58, [66, 5], ⟨249, true, (734113/1000000)⟩⟩, ⟨.polynomial 59, [85, 84, 18], ⟨45, true, (13519/40000)⟩⟩, ⟨.polynomial 60, [86, 9, 31], ⟨14, true, (184697/500000)⟩⟩, ⟨.polynomial 61, [86, 83, 19], ⟨56, true, (156291/500000)⟩⟩, ⟨.polynomial 62, [11, 84, 65], ⟨16, true, (311893/1000000)⟩⟩, ⟨.polynomial 63, [20, 80, 74], ⟨239, true, (63923/200000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (63923/200000)⟩, ⟨16, true, (311893/1000000)⟩, ⟨56, true, (156291/500000)⟩, ⟨14, true, (184697/500000)⟩, ⟨45, true, (13519/40000)⟩, ⟨249, true, (734113/1000000)⟩, ⟨236, true, (22413/200000)⟩, ⟨157, true, (7889/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [83, 34, 26], ⟨245, true, (329123/1000000)⟩⟩, ⟨.polynomial 64, [84, 13, 73], ⟨247, true, (336321/1000000)⟩⟩, ⟨.polynomial 65, [61, 83, 17], ⟨247, false, (530859/1000000)⟩⟩, ⟨.polynomial 65, [62, 1, 84], ⟨479, false, (221423/500000)⟩⟩, ⟨.polynomial 66, [86, 85, 18], ⟨259, true, (64333/200000)⟩⟩, ⟨.polynomial 67, [24, 82, 31], ⟨345, true, (283817/1000000)⟩⟩, ⟨.polynomial 69, [83, 26, 74], ⟨358, true, (154981/500000)⟩⟩, ⟨.polynomial 70, [83, 23, 74], ⟨136, true, (30721/100000)⟩⟩]
def state22 : List Endpoint := [⟨136, true, (30721/100000)⟩, ⟨358, true, (154981/500000)⟩, ⟨345, true, (283817/1000000)⟩, ⟨259, true, (64333/200000)⟩, ⟨479, false, (221423/500000)⟩, ⟨247, false, (530859/1000000)⟩, ⟨247, true, (336321/1000000)⟩, ⟨245, true, (329123/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [84, 83, 32], ⟨139, true, (60563/200000)⟩⟩, ⟨.polynomial 72, [31, 77, 75], ⟨578, true, (156291/500000)⟩⟩, ⟨.polynomial 9, [43, 46, 103, 15, 70], ⟨29, true, (26463/200000)⟩⟩, ⟨.polynomial 84, [51, 92, 11, 9, 70], ⟨237, true, (68069/500000)⟩⟩, ⟨.polynomial 73, [97, 17, 12, 41, 69], ⟨234, true, (125149/1000000)⟩⟩, ⟨.polynomial 74, [98, 51, 13, 6, 64], ⟨235, true, (191549/1000000)⟩⟩, ⟨.polynomial 85, [18, 97, 105, 13, 79], ⟨456, true, (23721/250000)⟩⟩, ⟨.polynomial 14, [18, 98, 106, 99, 80], ⟨146, true, (37813/250000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (37813/250000)⟩, ⟨456, true, (23721/250000)⟩, ⟨235, true, (191549/1000000)⟩, ⟨234, true, (125149/1000000)⟩, ⟨237, true, (68069/500000)⟩, ⟨29, true, (26463/200000)⟩, ⟨578, true, (156291/500000)⟩, ⟨139, true, (60563/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 15, [3, 0, 99, 96, 76], ⟨346, true, (12177/125000)⟩⟩, ⟨.polynomial 86, [100, 32, 22, 89, 14], ⟨469, true, (43027/250000)⟩⟩, ⟨.polynomial 16, [12, 87, 96, 91, 68], ⟨359, true, (253449/1000000)⟩⟩, ⟨.polynomial 19, [99, 88, 10, 93, 47], ⟨149, true, (31993/200000)⟩⟩, ⟨.polynomial 78, [18, 44, 101, 55, 16], ⟨127, true, (120321/1000000)⟩⟩, ⟨.polynomial 79, [10, 1, 108, 26, 83], ⟨129, true, (55151/500000)⟩⟩, ⟨.polynomial 87, [9, 35, 102, 32, 52, 112, 82], ⟨37, true, (27651/200000)⟩⟩, ⟨.polynomial 27, [7, 104, 90, 28, 95, 1, 50], ⟨147, true, (152741/1000000)⟩⟩]
def state24 : List Endpoint := [⟨147, true, (152741/1000000)⟩, ⟨37, true, (27651/200000)⟩, ⟨129, true, (55151/500000)⟩, ⟨127, true, (120321/1000000)⟩, ⟨149, true, (31993/200000)⟩, ⟨359, true, (253449/1000000)⟩, ⟨469, true, (43027/250000)⟩, ⟨346, true, (12177/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨147, true, (152741/1000000)⟩, ⟨37, true, (27651/200000)⟩, ⟨129, true, (55151/500000)⟩, ⟨127, true, (120321/1000000)⟩, ⟨149, true, (31993/200000)⟩, ⟨359, true, (253449/1000000)⟩, ⟨469, true, (43027/250000)⟩, ⟨346, true, (12177/125000)⟩, ⟨456, true, (23721/250000)⟩, ⟨235, true, (191549/1000000)⟩, ⟨234, true, (125149/1000000)⟩, ⟨237, true, (68069/500000)⟩, ⟨29, true, (26463/200000)⟩, ⟨578, true, (156291/500000)⟩, ⟨139, true, (60563/200000)⟩, ⟨136, true, (30721/100000)⟩, ⟨358, true, (154981/500000)⟩, ⟨259, true, (64333/200000)⟩, ⟨247, false, (530859/1000000)⟩, ⟨247, true, (336321/1000000)⟩, ⟨239, true, (63923/200000)⟩, ⟨16, true, (311893/1000000)⟩, ⟨56, true, (156291/500000)⟩, ⟨14, true, (184697/500000)⟩, ⟨45, true, (13519/40000)⟩, ⟨249, true, (734113/1000000)⟩, ⟨236, true, (22413/200000)⟩, ⟨157, true, (7889/62500)⟩, ⟨679, true, (134263/1000000)⟩, ⟨267, true, (150321/1000000)⟩, ⟨17, true, (125893/1000000)⟩, ⟨579, true, (27133/200000)⟩, ⟨479, true, (62077/250000)⟩, ⟨569, true, (136673/1000000)⟩, ⟨179, true, (23363/200000)⟩, ⟨24, true, (417517/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 42, 48, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 28, [35, 65, 71, 80, 79, 9, 44], ⟨26, true, (1917/8000)⟩⟩, ⟨.polynomial 30, [11, 34, 26, 66, 21, 9, 43], ⟨256, true, (146121/1000000)⟩⟩, ⟨.polynomial 80, [37, 36, 25, 71, 83, 34, 50], ⟨79, true, (123963/1000000)⟩⟩, ⟨.polynomial 36, [2, 82, 74], ⟨24, true, (681/1600)⟩⟩, ⟨.polynomial 39, [82, 34, 4], ⟨14, true, (185817/500000)⟩⟩, ⟨.polynomial 43, [16, 74, 68], ⟨239, true, (161069/500000)⟩⟩, ⟨.polynomial 44, [77, 4, 14], ⟨245, true, (66801/200000)⟩⟩, ⟨.polynomial 46, [10, 36, 62], ⟨126, true, (181821/500000)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (181821/500000)⟩, ⟨245, true, (66801/200000)⟩, ⟨239, true, (161069/500000)⟩, ⟨14, true, (185817/500000)⟩, ⟨24, true, (681/1600)⟩, ⟨79, true, (123963/1000000)⟩, ⟨256, true, (146121/1000000)⟩, ⟨26, true, (1917/8000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [15, 73, 16], ⟨345, true, (2853/10000)⟩⟩, ⟨.polynomial 81, [52, 73, 9], ⟨347, false, (294153/500000)⟩⟩, ⟨.polynomial 54, [68, 28], ⟨248, true, (6711/50000)⟩⟩, ⟨.polynomial 55, [24, 52], ⟨357, true, (175117/1000000)⟩⟩, ⟨.polynomial 57, [3], ⟨135, false, (7147/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [66, 84, 92, 12, 25, 60], ⟨269, false, (302621/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 85, 93, 13, 38, 7], ⟨456, true, (95579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [68, 86, 94, 14, 10, 87], ⟨146, true, (15157/100000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (15157/100000)⟩, ⟨456, true, (95579/1000000)⟩, ⟨269, false, (302621/500000)⟩, ⟨135, false, (7147/10000)⟩, ⟨357, true, (175117/1000000)⟩, ⟨248, true, (6711/50000)⟩, ⟨347, false, (294153/500000)⟩, ⟨345, true, (2853/10000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 4, 93, 17, 91, 30, 73], ⟨179, true, (117097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [68, 80, 14, 18, 41, 8, 78], ⟨457, true, (154943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [69, 81, 15, 19, 40, 83, 51], ⟨567, true, (25631/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [68, 4, 17, 90, 92, 86, 35], ⟨368, true, (62267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [68, 4, 12, 91, 30, 88], ⟨346, true, (48731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [39, 81, 50, 92, 38, 82, 52], ⟨569, true, (140533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [69, 54, 91, 41, 32, 16], ⟨237, true, (68783/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [69, 50, 26, 93, 49, 88, 38], ⟨367, true, (1908/15625)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (1908/15625)⟩, ⟨237, true, (68783/500000)⟩, ⟨569, true, (140533/1000000)⟩, ⟨346, true, (48731/500000)⟩, ⟨368, true, (62267/500000)⟩, ⟨567, true, (25631/200000)⟩, ⟨457, true, (154943/1000000)⟩, ⟨179, true, (117097/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [61, 79, 53, 27, 49, 28, 30], ⟨479, true, (62853/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [62, 80, 54, 28, 42, 82, 3], ⟨579, true, (2156/15625)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 54, 95, 55, 107, 47, 101], ⟨17, true, (63317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [71, 12, 92, 6, 4, 46, 97], ⟨267, true, (152767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [72, 13, 93, 7, 91, 3, 2], ⟨679, true, (33873/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 89, 5, 8, 95, 91, 56], ⟨156, true, (201479/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [71, 86, 10, 95, 17, 70], ⟨136, false, (275349/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 86, 7, 95, 97, 1], ⟨157, true, (63463/500000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (63463/500000)⟩, ⟨136, false, (275349/500000)⟩, ⟨156, true, (201479/1000000)⟩, ⟨679, true, (33873/250000)⟩, ⟨267, true, (152767/1000000)⟩, ⟨17, true, (63317/500000)⟩, ⟨579, true, (2156/15625)⟩, ⟨479, true, (62853/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨157, true, (63463/500000)⟩, ⟨679, true, (33873/250000)⟩, ⟨267, true, (152767/1000000)⟩, ⟨17, true, (63317/500000)⟩, ⟨579, true, (2156/15625)⟩, ⟨479, true, (62853/250000)⟩, ⟨367, true, (1908/15625)⟩, ⟨237, true, (68783/500000)⟩, ⟨569, true, (140533/1000000)⟩, ⟨346, true, (48731/500000)⟩, ⟨368, true, (62267/500000)⟩, ⟨567, true, (25631/200000)⟩, ⟨457, true, (154943/1000000)⟩, ⟨179, true, (117097/1000000)⟩, ⟨456, true, (95579/1000000)⟩, ⟨269, false, (302621/500000)⟩, ⟨135, false, (7147/10000)⟩, ⟨248, true, (6711/50000)⟩, ⟨24, true, (681/1600)⟩, ⟨256, true, (146121/1000000)⟩, ⟨147, true, (152741/1000000)⟩, ⟨129, true, (55151/500000)⟩, ⟨359, true, (253449/1000000)⟩, ⟨235, true, (191549/1000000)⟩, ⟨234, true, (125149/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 28, 30, 32, 34, 37, 41, 42, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [25, 43, 45, 11, 23, 7, 62], ⟨236, true, (14409/125000)⟩⟩, ⟨.polynomial 58, [50, 2], ⟨249, true, (367671/500000)⟩⟩, ⟨.polynomial 59, [69, 68, 14], ⟨45, true, (340943/1000000)⟩⟩, ⟨.polynomial 60, [70, 6, 23], ⟨14, true, (2979/8000)⟩⟩, ⟨.polynomial 61, [70, 67, 15], ⟨56, true, (62831/200000)⟩⟩, ⟨.polynomial 62, [8, 68, 49], ⟨16, true, (156317/500000)⟩⟩, ⟨.polynomial 63, [13, 64, 58], ⟨239, true, (161783/500000)⟩⟩, ⟨.polynomial 83, [67, 26, 21], ⟨245, true, (3347/10000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (3347/10000)⟩, ⟨239, true, (161783/500000)⟩, ⟨16, true, (156317/500000)⟩, ⟨56, true, (62831/200000)⟩, ⟨14, true, (2979/8000)⟩, ⟨45, true, (340943/1000000)⟩, ⟨249, true, (367671/500000)⟩, ⟨236, true, (14409/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [68, 10, 57], ⟨247, true, (338767/1000000)⟩⟩, ⟨.polynomial 65, [45, 67, 14], ⟨247, false, (105551/200000)⟩⟩, ⟨.polynomial 65, [46, 1, 68], ⟨479, false, (1101/2500)⟩⟩, ⟨.polynomial 66, [70, 69, 15], ⟨259, true, (20249/62500)⟩⟩, ⟨.polynomial 67, [21, 66, 26], ⟨345, true, (286041/1000000)⟩⟩, ⟨.polynomial 68, [22, 19, 62], ⟨347, true, (156287/500000)⟩⟩, ⟨.polynomial 69, [68, 24, 59], ⟨358, true, (155267/500000)⟩⟩, ⟨.polynomial 70, [68, 21, 59], ⟨136, true, (19257/62500)⟩⟩]
def state30 : List Endpoint := [⟨136, true, (19257/62500)⟩, ⟨358, true, (155267/500000)⟩, ⟨347, true, (156287/500000)⟩, ⟨345, true, (286041/1000000)⟩, ⟨259, true, (20249/62500)⟩, ⟨479, false, (1101/2500)⟩, ⟨247, false, (105551/200000)⟩, ⟨247, true, (338767/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 71, [69, 68, 29], ⟨139, true, (303097/1000000)⟩⟩, ⟨.polynomial 72, [28, 62, 60], ⟨578, true, (62831/200000)⟩⟩, ⟨.polynomial 9, [36, 39, 88, 16, 55], ⟨29, true, (67301/500000)⟩⟩, ⟨.polynomial 84, [43, 77, 12, 10, 55], ⟨237, true, (8689/62500)⟩⟩, ⟨.polynomial 73, [82, 18, 13, 37, 54], ⟨234, true, (32051/250000)⟩⟩, ⟨.polynomial 74, [83, 43, 14, 6, 49], ⟨235, true, (48469/250000)⟩⟩, ⟨.polynomial 85, [19, 82, 90, 14, 64], ⟨456, true, (961/10000)⟩⟩, ⟨.polynomial 14, [19, 83, 91, 84, 65], ⟨146, true, (37919/250000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (37919/250000)⟩, ⟨456, true, (961/10000)⟩, ⟨235, true, (48469/250000)⟩, ⟨234, true, (32051/250000)⟩, ⟨237, true, (8689/62500)⟩, ⟨29, true, (67301/500000)⟩, ⟨578, true, (62831/200000)⟩, ⟨139, true, (303097/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 15, [3, 0, 84, 81, 61], ⟨346, true, (49009/500000)⟩⟩, ⟨.polynomial 86, [85, 30, 23, 74, 15], ⟨469, true, (173883/1000000)⟩⟩, ⟨.polynomial 16, [13, 72, 81, 76, 53], ⟨359, true, (2033/8000)⟩⟩, ⟨.polynomial 19, [84, 73, 10, 78, 43], ⟨149, true, (32137/200000)⟩⟩, ⟨.polynomial 78, [19, 41, 86, 48, 17], ⟨127, true, (15291/125000)⟩⟩, ⟨.polynomial 79, [10, 1, 93, 27, 68], ⟨129, true, (111013/1000000)⟩⟩, ⟨.polynomial 27, [6, 88, 74, 28, 79, 0, 45], ⟨147, true, (76677/500000)⟩⟩, ⟨.polynomial 28, [49, 85, 91, 100, 99, 9, 64], ⟨26, true, (120891/500000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (120891/500000)⟩, ⟨147, true, (76677/500000)⟩, ⟨129, true, (111013/1000000)⟩, ⟨127, true, (15291/125000)⟩, ⟨149, true, (32137/200000)⟩, ⟨359, true, (2033/8000)⟩, ⟨469, true, (173883/1000000)⟩, ⟨346, true, (49009/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 88, [50, 85, 28, 12, 102, 18, 69], ⟨37, true, (140539/1000000)⟩⟩, ⟨.polynomial 30, [12, 41, 31, 87, 26, 10, 64], ⟨256, true, (37097/250000)⟩⟩, ⟨.polynomial 80, [52, 47, 30, 92, 104, 39, 71], ⟨79, true, (125869/1000000)⟩⟩, ⟨.polynomial 36, [3, 103, 95], ⟨24, true, (213891/500000)⟩⟩, ⟨.polynomial 39, [103, 39, 5], ⟨14, true, (93247/250000)⟩⟩, ⟨.polynomial 43, [17, 95, 89], ⟨239, true, (10157/31250)⟩⟩, ⟨.polynomial 44, [98, 4, 15], ⟨245, true, (21093/62500)⟩⟩, ⟨.polynomial 46, [10, 41, 83], ⟨126, true, (73619/200000)⟩⟩]
def state33 : List Endpoint := [⟨126, true, (73619/200000)⟩, ⟨245, true, (21093/62500)⟩, ⟨239, true, (10157/31250)⟩, ⟨14, true, (93247/250000)⟩, ⟨24, true, (213891/500000)⟩, ⟨79, true, (125869/1000000)⟩, ⟨256, true, (37097/250000)⟩, ⟨37, true, (140539/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [15, 94, 17], ⟨345, true, (143559/500000)⟩⟩, ⟨.polynomial 81, [73, 94, 10], ⟨347, false, (587693/1000000)⟩⟩, ⟨.polynomial 54, [89, 32], ⟨248, true, (67533/500000)⟩⟩, ⟨.polynomial 55, [25, 73], ⟨357, true, (87999/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨135, false, (356441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [87, 105, 113, 13, 26, 81], ⟨269, false, (604917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [88, 106, 114, 14, 43, 7], ⟨456, true, (6031/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [89, 107, 115, 15, 10, 108], ⟨146, true, (151763/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (151763/1000000)⟩, ⟨456, true, (6031/62500)⟩, ⟨269, false, (604917/1000000)⟩, ⟨135, false, (356441/500000)⟩, ⟨357, true, (87999/500000)⟩, ⟨248, true, (67533/500000)⟩, ⟨347, false, (587693/1000000)⟩, ⟨345, true, (143559/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, true, (151763/1000000)⟩, ⟨456, true, (6031/62500)⟩, ⟨269, false, (604917/1000000)⟩, ⟨135, false, (356441/500000)⟩, ⟨357, true, (87999/500000)⟩, ⟨248, true, (67533/500000)⟩, ⟨347, false, (587693/1000000)⟩, ⟨345, true, (143559/500000)⟩, ⟨126, true, (73619/200000)⟩, ⟨239, true, (10157/31250)⟩, ⟨24, true, (213891/500000)⟩, ⟨79, true, (125869/1000000)⟩, ⟨256, true, (37097/250000)⟩, ⟨37, true, (140539/1000000)⟩, ⟨147, true, (76677/500000)⟩, ⟨129, true, (111013/1000000)⟩, ⟨127, true, (15291/125000)⟩, ⟨149, true, (32137/200000)⟩, ⟨359, true, (2033/8000)⟩, ⟨469, true, (173883/1000000)⟩, ⟨235, true, (48469/250000)⟩, ⟨234, true, (32051/250000)⟩, ⟨139, true, (303097/1000000)⟩, ⟨136, true, (19257/62500)⟩, ⟨358, true, (155267/500000)⟩, ⟨259, true, (20249/62500)⟩, ⟨247, false, (105551/200000)⟩, ⟨247, true, (338767/1000000)⟩, ⟨16, true, (156317/500000)⟩, ⟨56, true, (62831/200000)⟩, ⟨45, true, (340943/1000000)⟩, ⟨249, true, (367671/500000)⟩, ⟨236, true, (14409/125000)⟩, ⟨157, true, (63463/500000)⟩, ⟨679, true, (33873/250000)⟩, ⟨267, true, (152767/1000000)⟩, ⟨579, true, (2156/15625)⟩, ⟨479, true, (62853/250000)⟩, ⟨569, true, (140533/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 27, 31, 32, 33, 36, 38, 39, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 4, 80, 13, 78, 22, 60], ⟨179, true, (117129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [55, 67, 12, 14, 31, 8, 65], ⟨457, true, (156101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [56, 68, 13, 15, 31, 70, 40], ⟨567, true, (129203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [55, 4, 15, 77, 79, 73, 27], ⟨368, true, (124617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 4, 12, 78, 25, 75], ⟨346, true, (98031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [31, 68, 40, 79, 30, 69, 41], ⟨569, true, (14163/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [56, 43, 78, 33, 27, 15], ⟨237, true, (34979/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [56, 40, 23, 80, 39, 75, 30], ⟨367, true, (12277/100000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (12277/100000)⟩, ⟨237, true, (34979/250000)⟩, ⟨569, true, (14163/100000)⟩, ⟨346, true, (98031/1000000)⟩, ⟨368, true, (124617/1000000)⟩, ⟨567, true, (129203/1000000)⟩, ⟨457, true, (156101/1000000)⟩, ⟨179, true, (117129/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [48, 66, 43, 24, 39, 25, 27], ⟨479, true, (126233/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [49, 67, 44, 25, 34, 69, 3], ⟨579, true, (69363/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [12, 44, 82, 45, 94, 38, 88], ⟨17, true, (63383/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 12, 79, 6, 4, 38, 84], ⟨267, true, (153867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [59, 13, 80, 7, 78, 3, 2], ⟨679, true, (16991/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [19, 76, 5, 8, 82, 78, 46], ⟨156, true, (101023/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [58, 73, 10, 82, 17, 57], ⟨136, false, (549631/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 73, 7, 82, 84, 1], ⟨157, true, (31817/250000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (31817/250000)⟩, ⟨136, false, (549631/1000000)⟩, ⟨156, true, (101023/500000)⟩, ⟨679, true, (16991/125000)⟩, ⟨267, true, (153867/1000000)⟩, ⟨17, true, (63383/500000)⟩, ⟨579, true, (69363/500000)⟩, ⟨479, true, (126233/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [55, 73, 75, 13, 36, 9, 92], ⟨236, true, (29/250)⟩⟩, ⟨.polynomial 58, [80, 4], ⟨249, true, (367889/500000)⟩⟩, ⟨.polynomial 59, [99, 98, 16], ⟨45, true, (342101/1000000)⟩⟩, ⟨.polynomial 60, [100, 8, 33], ⟨14, true, (1166/3125)⟩⟩, ⟨.polynomial 61, [100, 97, 17], ⟨56, true, (315203/1000000)⟩⟩, ⟨.polynomial 62, [10, 98, 79], ⟨16, true, (156383/500000)⟩⟩, ⟨.polynomial 63, [15, 94, 88], ⟨239, true, (81479/250000)⟩⟩, ⟨.polynomial 83, [97, 35, 24], ⟨245, true, (84471/250000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (84471/250000)⟩, ⟨239, true, (81479/250000)⟩, ⟨16, true, (156383/500000)⟩, ⟨56, true, (315203/1000000)⟩, ⟨14, true, (1166/3125)⟩, ⟨45, true, (342101/1000000)⟩, ⟨249, true, (367889/500000)⟩, ⟨236, true, (29/250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨245, true, (84471/250000)⟩, ⟨239, true, (81479/250000)⟩, ⟨16, true, (156383/500000)⟩, ⟨56, true, (315203/1000000)⟩, ⟨14, true, (1166/3125)⟩, ⟨45, true, (342101/1000000)⟩, ⟨249, true, (367889/500000)⟩, ⟨236, true, (29/250)⟩, ⟨157, true, (31817/250000)⟩, ⟨679, true, (16991/125000)⟩, ⟨267, true, (153867/1000000)⟩, ⟨17, true, (63383/500000)⟩, ⟨579, true, (69363/500000)⟩, ⟨479, true, (126233/500000)⟩, ⟨367, true, (12277/100000)⟩, ⟨569, true, (14163/100000)⟩, ⟨346, true, (98031/1000000)⟩, ⟨368, true, (124617/1000000)⟩, ⟨567, true, (129203/1000000)⟩, ⟨179, true, (117129/1000000)⟩, ⟨456, true, (6031/62500)⟩, ⟨269, false, (604917/1000000)⟩, ⟨135, false, (356441/500000)⟩, ⟨248, true, (67533/500000)⟩, ⟨24, true, (213891/500000)⟩, ⟨147, true, (76677/500000)⟩, ⟨129, true, (111013/1000000)⟩, ⟨359, true, (2033/8000)⟩, ⟨234, true, (32051/250000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨35, false, (809751/1000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 29, 34, 38, 39, 42, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [64, 10, 53], ⟨247, true, (339867/1000000)⟩⟩, ⟨.polynomial 65, [41, 63, 14], ⟨247, false, (526701/1000000)⟩⟩, ⟨.polynomial 65, [42, 1, 64], ⟨479, false, (4393/10000)⟩⟩, ⟨.polynomial 66, [66, 65, 15], ⟨259, true, (162363/500000)⟩⟩, ⟨.polynomial 67, [20, 62, 24], ⟨345, true, (287527/1000000)⟩⟩, ⟨.polynomial 68, [21, 19, 58], ⟨347, true, (313801/1000000)⟩⟩, ⟨.polynomial 69, [64, 23, 55], ⟨358, true, (310617/1000000)⟩⟩, ⟨.polynomial 70, [64, 21, 55], ⟨136, true, (30877/100000)⟩⟩]
def state38 : List Endpoint := [⟨136, true, (30877/100000)⟩, ⟨358, true, (310617/1000000)⟩, ⟨347, true, (313801/1000000)⟩, ⟨345, true, (287527/1000000)⟩, ⟨259, true, (162363/500000)⟩, ⟨479, false, (4393/10000)⟩, ⟨247, false, (526701/1000000)⟩, ⟨247, true, (339867/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [65, 64, 27], ⟨139, true, (303129/1000000)⟩⟩, ⟨.polynomial 72, [27, 58, 56], ⟨578, true, (315203/1000000)⟩⟩, ⟨.polynomial 9, [34, 36, 84, 16, 51], ⟨29, true, (67641/500000)⟩⟩, ⟨.polynomial 84, [39, 73, 12, 10, 51], ⟨237, true, (140673/1000000)⟩⟩, ⟨.polynomial 73, [78, 18, 13, 35, 50], ⟨234, true, (4029/31250)⟩⟩, ⟨.polynomial 74, [79, 40, 14, 6, 45], ⟨235, true, (195157/1000000)⟩⟩, ⟨.polynomial 85, [19, 78, 86, 14, 60], ⟨456, true, (96717/1000000)⟩⟩, ⟨.polynomial 14, [19, 79, 87, 80, 61], ⟨146, true, (75891/500000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (75891/500000)⟩, ⟨456, true, (96717/1000000)⟩, ⟨235, true, (195157/1000000)⟩, ⟨234, true, (4029/31250)⟩, ⟨237, true, (140673/1000000)⟩, ⟨29, true, (67641/500000)⟩, ⟨578, true, (315203/1000000)⟩, ⟨139, true, (303129/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 15, [3, 0, 80, 77, 57], ⟨346, true, (49081/500000)⟩⟩, ⟨.polynomial 86, [81, 30, 23, 70, 15], ⟨469, true, (34899/200000)⟩⟩, ⟨.polynomial 16, [13, 68, 77, 72, 49], ⟨359, true, (254577/1000000)⟩⟩, ⟨.polynomial 19, [80, 69, 10, 74, 41], ⟨149, true, (80551/500000)⟩⟩, ⟨.polynomial 78, [19, 39, 82, 45, 17], ⟨127, true, (61541/500000)⟩⟩, ⟨.polynomial 79, [10, 1, 89, 27, 64], ⟨129, true, (27817/250000)⟩⟩, ⟨.polynomial 27, [6, 84, 70, 28, 75, 0, 43], ⟨147, true, (153559/1000000)⟩⟩, ⟨.polynomial 28, [47, 81, 87, 96, 95, 9, 60], ⟨26, true, (242493/1000000)⟩⟩]
def state40 : List Endpoint := [⟨26, true, (242493/1000000)⟩, ⟨147, true, (153559/1000000)⟩, ⟨129, true, (27817/250000)⟩, ⟨127, true, (61541/500000)⟩, ⟨149, true, (80551/500000)⟩, ⟨359, true, (254577/1000000)⟩, ⟨469, true, (34899/200000)⟩, ⟨346, true, (49081/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 88, [48, 81, 28, 12, 98, 18, 65], ⟨37, true, (28349/200000)⟩⟩, ⟨.polynomial 30, [12, 40, 31, 83, 26, 10, 60], ⟨256, true, (74643/500000)⟩⟩, ⟨.polynomial 80, [50, 45, 30, 88, 100, 39, 67], ⟨79, true, (1011/8000)⟩⟩, ⟨.polynomial 36, [3, 99, 91], ⟨24, true, (428493/1000000)⟩⟩, ⟨.polynomial 39, [99, 39, 5], ⟨14, true, (14933/40000)⟩⟩, ⟨.polynomial 43, [17, 91, 85], ⟨239, true, (326673/1000000)⟩⟩, ⟨.polynomial 44, [94, 4, 15], ⟨245, true, (339003/1000000)⟩⟩, ⟨.polynomial 89, [95, 71, 13], ⟨269, false, (9448/15625)⟩⟩]
def state41 : List Endpoint := [⟨269, false, (9448/15625)⟩, ⟨245, true, (339003/1000000)⟩, ⟨239, true, (326673/1000000)⟩, ⟨14, true, (14933/40000)⟩, ⟨24, true, (428493/1000000)⟩, ⟨79, true, (1011/8000)⟩, ⟨256, true, (74643/500000)⟩, ⟨37, true, (28349/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [11, 42, 80], ⟨126, true, (369949/1000000)⟩⟩, ⟨.polynomial 47, [16, 91, 18], ⟨345, true, (287879/1000000)⟩⟩, ⟨.polynomial 81, [70, 91, 11], ⟨347, false, (18359/31250)⟩⟩, ⟨.polynomial 54, [86, 33], ⟨248, true, (67677/500000)⟩⟩, ⟨.polynomial 55, [26, 70], ⟨357, true, (88293/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨135, false, (712121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [84, 102, 110, 14, 43, 7], ⟨456, true, (24219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [85, 103, 111, 15, 10, 104], ⟨146, true, (151811/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (151811/1000000)⟩, ⟨456, true, (24219/250000)⟩, ⟨135, false, (712121/1000000)⟩, ⟨357, true, (88293/500000)⟩, ⟨248, true, (67677/500000)⟩, ⟨347, false, (18359/31250)⟩, ⟨345, true, (287879/1000000)⟩, ⟨126, true, (369949/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 3, 110, 15, 108, 31, 90], ⟨179, true, (117133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [85, 97, 14, 16, 46, 7, 95], ⟨457, true, (78251/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [86, 98, 15, 17, 45, 100, 57], ⟨567, true, (25923/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [85, 4, 17, 107, 109, 103, 36], ⟨368, true, (124629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [85, 4, 11, 108, 31, 105], ⟨346, true, (98167/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [43, 98, 55, 109, 41, 99, 57], ⟨569, true, (141989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [86, 59, 108, 45, 33, 16], ⟨237, true, (70523/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [86, 55, 26, 110, 54, 105, 39], ⟨367, true, (6149/50000)⟩⟩]
def state43 : List Endpoint := [⟨367, true, (6149/50000)⟩, ⟨237, true, (70523/500000)⟩, ⟨569, true, (141989/1000000)⟩, ⟨346, true, (98167/1000000)⟩, ⟨368, true, (124629/1000000)⟩, ⟨567, true, (25923/200000)⟩, ⟨457, true, (78251/500000)⟩, ⟨179, true, (117133/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨367, true, (6149/50000)⟩, ⟨237, true, (70523/500000)⟩, ⟨569, true, (141989/1000000)⟩, ⟨346, true, (98167/1000000)⟩, ⟨368, true, (124629/1000000)⟩, ⟨567, true, (25923/200000)⟩, ⟨457, true, (78251/500000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨456, true, (24219/250000)⟩, ⟨135, false, (712121/1000000)⟩, ⟨248, true, (67677/500000)⟩, ⟨347, false, (18359/31250)⟩, ⟨269, false, (9448/15625)⟩, ⟨24, true, (428493/1000000)⟩, ⟨256, true, (74643/500000)⟩, ⟨147, true, (153559/1000000)⟩, ⟨129, true, (27817/250000)⟩, ⟨127, true, (61541/500000)⟩, ⟨149, true, (80551/500000)⟩, ⟨359, true, (254577/1000000)⟩, ⟨469, true, (34899/200000)⟩, ⟨235, true, (195157/1000000)⟩, ⟨234, true, (4029/31250)⟩, ⟨259, true, (162363/500000)⟩, ⟨247, true, (339867/1000000)⟩, ⟨16, true, (156383/500000)⟩, ⟨249, true, (367889/500000)⟩, ⟨157, true, (31817/250000)⟩, ⟨679, true, (16991/125000)⟩, ⟨267, true, (153867/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 16, 20, 22, 25, 26, 27, 28, 29, 30, 34, 35, 44, 47, 50, 54, 56, 57, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [31, 48, 29, 17, 26, 18, 20], ⟨479, true, (252943/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [32, 49, 30, 18, 24, 51, 3], ⟨579, true, (4343/31250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 30, 64, 31, 76, 27, 70], ⟨17, true, (317/2500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [41, 11, 61, 6, 4, 27, 66], ⟨267, true, (77189/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [42, 12, 62, 7, 60, 3, 2], ⟨679, true, (27219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [16, 58, 5, 8, 64, 60, 32], ⟨156, true, (202303/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [41, 55, 10, 64, 15, 40], ⟨136, false, (109837/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 55, 7, 64, 66, 1], ⟨157, true, (25483/200000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (25483/200000)⟩, ⟨136, false, (109837/200000)⟩, ⟨156, true, (202303/1000000)⟩, ⟨679, true, (27219/200000)⟩, ⟨267, true, (77189/500000)⟩, ⟨17, true, (317/2500)⟩, ⟨579, true, (4343/31250)⟩, ⟨479, true, (252943/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [38, 55, 57, 13, 29, 9, 74], ⟨236, true, (931/8000)⟩⟩, ⟨.polynomial 58, [62, 4], ⟨249, true, (147189/200000)⟩⟩, ⟨.polynomial 59, [81, 80, 16], ⟨45, true, (171251/500000)⟩⟩, ⟨.polynomial 60, [82, 8, 26], ⟨14, true, (373359/1000000)⟩⟩, ⟨.polynomial 61, [82, 79, 17], ⟨56, true, (63123/200000)⟩⟩, ⟨.polynomial 62, [10, 80, 61], ⟨16, true, (391/1250)⟩⟩, ⟨.polynomial 63, [15, 76, 70], ⟨239, true, (163523/500000)⟩⟩, ⟨.polynomial 83, [79, 29, 23], ⟨245, true, (169581/500000)⟩⟩]
def state45 : List Endpoint := [⟨245, true, (169581/500000)⟩, ⟨239, true, (163523/500000)⟩, ⟨16, true, (391/1250)⟩, ⟨56, true, (63123/200000)⟩, ⟨14, true, (373359/1000000)⟩, ⟨45, true, (171251/500000)⟩, ⟨249, true, (147189/200000)⟩, ⟨236, true, (931/8000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [80, 12, 69], ⟨247, true, (170189/500000)⟩⟩, ⟨.polynomial 65, [58, 79, 16], ⟨247, false, (32889/62500)⟩⟩, ⟨.polynomial 65, [59, 1, 80], ⟨479, false, (438789/1000000)⟩⟩, ⟨.polynomial 66, [82, 81, 17], ⟨259, true, (20311/62500)⟩⟩, ⟨.polynomial 67, [23, 78, 28], ⟨345, true, (288043/1000000)⟩⟩, ⟨.polynomial 68, [24, 21, 74], ⟨347, true, (314147/1000000)⟩⟩, ⟨.polynomial 69, [80, 26, 71], ⟨358, true, (310629/1000000)⟩⟩, ⟨.polynomial 70, [80, 23, 71], ⟨136, true, (15449/50000)⟩⟩]
def state46 : List Endpoint := [⟨136, true, (15449/50000)⟩, ⟨358, true, (310629/1000000)⟩, ⟨347, true, (314147/1000000)⟩, ⟨345, true, (288043/1000000)⟩, ⟨259, true, (20311/62500)⟩, ⟨479, false, (438789/1000000)⟩, ⟨247, false, (32889/62500)⟩, ⟨247, true, (170189/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 71, [81, 80, 31], ⟨139, true, (303133/1000000)⟩⟩, ⟨.polynomial 9, [38, 41, 99, 15, 67], ⟨29, true, (847/6250)⟩⟩, ⟨.polynomial 84, [48, 88, 11, 9, 67], ⟨237, true, (70691/500000)⟩⟩, ⟨.polynomial 73, [93, 17, 12, 37, 66], ⟨234, true, (129229/1000000)⟩⟩, ⟨.polynomial 74, [94, 47, 13, 5, 61], ⟨235, true, (97889/500000)⟩⟩, ⟨.polynomial 85, [18, 93, 101, 13, 75], ⟨456, true, (24239/250000)⟩⟩, ⟨.polynomial 14, [18, 94, 102, 95, 76], ⟨146, true, (18977/125000)⟩⟩, ⟨.polynomial 15, [3, 0, 95, 92, 73], ⟨346, true, (98221/1000000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (98221/1000000)⟩, ⟨146, true, (18977/125000)⟩, ⟨456, true, (24239/250000)⟩, ⟨235, true, (97889/500000)⟩, ⟨234, true, (129229/1000000)⟩, ⟨237, true, (70691/500000)⟩, ⟨29, true, (847/6250)⟩, ⟨139, true, (303133/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 86, [96, 31, 22, 85, 14], ⟨469, true, (87383/500000)⟩⟩, ⟨.polynomial 16, [12, 83, 92, 87, 65], ⟨359, true, (127367/500000)⟩⟩, ⟨.polynomial 19, [95, 84, 9, 89, 43], ⟨149, true, (40319/250000)⟩⟩, ⟨.polynomial 78, [18, 42, 97, 50, 16], ⟨127, true, (7713/62500)⟩⟩, ⟨.polynomial 79, [10, 1, 104, 26, 80], ⟨129, true, (111363/1000000)⟩⟩, ⟨.polynomial 27, [6, 99, 85, 27, 90, 0, 49], ⟨147, true, (153667/1000000)⟩⟩, ⟨.polynomial 28, [51, 96, 102, 111, 110, 9, 76], ⟨26, true, (15173/62500)⟩⟩, ⟨.polynomial 88, [52, 96, 27, 12, 113, 17, 81], ⟨37, true, (2222/15625)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (2222/15625)⟩, ⟨26, true, (15173/62500)⟩, ⟨147, true, (153667/1000000)⟩, ⟨129, true, (111363/1000000)⟩, ⟨127, true, (7713/62500)⟩, ⟨149, true, (40319/250000)⟩, ⟨359, true, (127367/500000)⟩, ⟨469, true, (87383/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨37, true, (2222/15625)⟩, ⟨26, true, (15173/62500)⟩, ⟨147, true, (153667/1000000)⟩, ⟨129, true, (111363/1000000)⟩, ⟨127, true, (7713/62500)⟩, ⟨149, true, (40319/250000)⟩, ⟨359, true, (127367/500000)⟩, ⟨469, true, (87383/500000)⟩, ⟨346, true, (98221/1000000)⟩, ⟨456, true, (24239/250000)⟩, ⟨235, true, (97889/500000)⟩, ⟨234, true, (129229/1000000)⟩, ⟨237, true, (70691/500000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨136, true, (15449/50000)⟩, ⟨358, true, (310629/1000000)⟩, ⟨259, true, (20311/62500)⟩, ⟨247, false, (32889/62500)⟩, ⟨247, true, (170189/500000)⟩, ⟨239, true, (163523/500000)⟩, ⟨16, true, (391/1250)⟩, ⟨56, true, (63123/200000)⟩, ⟨14, true, (373359/1000000)⟩, ⟨45, true, (171251/500000)⟩, ⟨249, true, (147189/200000)⟩, ⟨236, true, (931/8000)⟩, ⟨157, true, (25483/200000)⟩, ⟨679, true, (27219/200000)⟩, ⟨267, true, (77189/500000)⟩, ⟨17, true, (317/2500)⟩, ⟨579, true, (4343/31250)⟩, ⟨479, true, (252943/1000000)⟩, ⟨569, true, (141989/1000000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨24, true, (428493/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨134, false, (166809227931/200000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 42, 47, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 30, [11, 32, 24, 63, 19, 9, 41], ⟨256, true, (74827/500000)⟩⟩, ⟨.polynomial 80, [35, 34, 23, 68, 80, 32, 48], ⟨79, true, (15819/125000)⟩⟩, ⟨.polynomial 36, [3, 79, 71], ⟨24, true, (13399/31250)⟩⟩, ⟨.polynomial 39, [79, 32, 5], ⟨14, true, (373467/1000000)⟩⟩, ⟨.polynomial 43, [16, 71, 65], ⟨239, true, (163691/500000)⟩⟩, ⟨.polynomial 44, [74, 4, 14], ⟨245, true, (33961/100000)⟩⟩, ⟨.polynomial 89, [75, 52, 13], ⟨269, false, (604401/1000000)⟩⟩, ⟨.polynomial 46, [11, 35, 60], ⟨126, true, (185393/500000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (185393/500000)⟩, ⟨269, false, (604401/1000000)⟩, ⟨245, true, (33961/100000)⟩, ⟨239, true, (163691/500000)⟩, ⟨14, true, (373467/1000000)⟩, ⟨24, true, (13399/31250)⟩, ⟨79, true, (15819/125000)⟩, ⟨256, true, (74827/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [16, 71, 17], ⟨345, true, (288177/1000000)⟩⟩, ⟨.polynomial 81, [51, 71, 11], ⟨347, false, (29369/50000)⟩⟩, ⟨.polynomial 54, [66, 27], ⟨248, true, (33871/250000)⟩⟩, ⟨.polynomial 57, [2], ⟨135, false, (711823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [63, 81, 89, 13, 35, 6], ⟨456, true, (4851/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [64, 82, 90, 14, 9, 83], ⟨146, true, (151831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 75, 12, 14, 37, 5, 73], ⟨457, true, (19581/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [65, 76, 13, 15, 36, 78, 47], ⟨567, true, (32441/250000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (32441/250000)⟩, ⟨457, true, (19581/125000)⟩, ⟨146, true, (151831/1000000)⟩, ⟨456, true, (4851/50000)⟩, ⟨135, false, (711823/1000000)⟩, ⟨248, true, (33871/250000)⟩, ⟨347, false, (29369/50000)⟩, ⟨345, true, (288177/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [64, 3, 15, 85, 87, 81, 31], ⟨368, true, (12463/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [64, 3, 9, 86, 28, 83], ⟨346, true, (98223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [35, 76, 46, 87, 34, 77, 48], ⟨569, true, (71061/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [65, 50, 86, 37, 30, 14], ⟨237, true, (70773/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [65, 46, 24, 88, 45, 83, 34], ⟨367, true, (1923/15625)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [57, 74, 49, 25, 45, 26, 28], ⟨479, true, (253143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [58, 75, 50, 26, 38, 77, 3], ⟨579, true, (139069/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [16, 50, 90, 51, 102, 43, 96], ⟨17, true, (6341/50000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (6341/50000)⟩, ⟨579, true, (139069/1000000)⟩, ⟨479, true, (253143/1000000)⟩, ⟨367, true, (1923/15625)⟩, ⟨237, true, (70773/500000)⟩, ⟨569, true, (71061/500000)⟩, ⟨346, true, (98223/1000000)⟩, ⟨368, true, (12463/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨17, true, (6341/50000)⟩, ⟨579, true, (139069/1000000)⟩, ⟨479, true, (253143/1000000)⟩, ⟨367, true, (1923/15625)⟩, ⟨237, true, (70773/500000)⟩, ⟨569, true, (71061/500000)⟩, ⟨346, true, (98223/1000000)⟩, ⟨368, true, (12463/100000)⟩, ⟨567, true, (32441/250000)⟩, ⟨457, true, (19581/125000)⟩, ⟨456, true, (4851/50000)⟩, ⟨135, false, (711823/1000000)⟩, ⟨248, true, (33871/250000)⟩, ⟨347, false, (29369/50000)⟩, ⟨269, false, (604401/1000000)⟩, ⟨24, true, (13399/31250)⟩, ⟨256, true, (74827/500000)⟩, ⟨147, true, (153667/1000000)⟩, ⟨129, true, (111363/1000000)⟩, ⟨359, true, (127367/500000)⟩, ⟨235, true, (97889/500000)⟩, ⟨234, true, (129229/1000000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨247, true, (170189/500000)⟩, ⟨157, true, (25483/200000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨578, false, (597581/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨138, false, (7950519967/12500000000)⟩, ⟨358, false, (89977/200000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 21, 23, 26, 27, 30, 34, 35, 37, 42, 50, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [33, 10, 53, 6, 4, 23, 58], ⟨267, true, (154607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [34, 11, 54, 7, 52, 3, 2], ⟨679, true, (68081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,1, false⟩, [15, 50, 5, 8, 56, 52, 26], ⟨156, true, (12651/62500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, false⟩, [34, 47, 10, 56, 14, 33], ⟨136, false, (54901/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [0, 47, 7, 56, 58, 1], ⟨157, true, (5099/40000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 2,3, false⟩, [31, 47, 49, 13, 25, 9, 66], ⟨236, true, (2331/20000)⟩⟩, ⟨.polynomial 58, [54, 4], ⟨249, true, (184003/250000)⟩⟩, ⟨.polynomial 59, [73, 72, 16], ⟨45, true, (42831/125000)⟩⟩]
def state52 : List Endpoint := [⟨45, true, (42831/125000)⟩, ⟨249, true, (184003/250000)⟩, ⟨236, true, (2331/20000)⟩, ⟨157, true, (5099/40000)⟩, ⟨136, false, (54901/100000)⟩, ⟨156, true, (12651/62500)⟩, ⟨679, true, (68081/500000)⟩, ⟨267, true, (154607/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 60, [74, 8, 25], ⟨14, true, (373487/1000000)⟩⟩, ⟨.polynomial 62, [9, 71, 52], ⟨16, true, (15641/50000)⟩⟩, ⟨.polynomial 63, [14, 67, 61], ⟨239, true, (163773/500000)⟩⟩, ⟨.polynomial 83, [70, 27, 21], ⟨245, true, (169837/500000)⟩⟩, ⟨.polynomial 64, [71, 11, 60], ⟨247, true, (340607/1000000)⟩⟩, ⟨.polynomial 65, [49, 70, 15], ⟨247, false, (65753/125000)⟩⟩, ⟨.polynomial 65, [50, 1, 71], ⟨479, false, (2741/6250)⟩⟩, ⟨.polynomial 66, [73, 72, 16], ⟨259, true, (325069/1000000)⟩⟩]
def state53 : List Endpoint := [⟨259, true, (325069/1000000)⟩, ⟨479, false, (2741/6250)⟩, ⟨247, false, (65753/125000)⟩, ⟨247, true, (340607/1000000)⟩, ⟨245, true, (169837/500000)⟩, ⟨239, true, (163773/500000)⟩, ⟨16, true, (15641/50000)⟩, ⟨14, true, (373487/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 67, [22, 69, 26], ⟨345, true, (288243/1000000)⟩⟩, ⟨.polynomial 68, [23, 20, 65], ⟨347, true, (62859/200000)⟩⟩, ⟨.polynomial 69, [71, 25, 62], ⟨358, true, (31063/100000)⟩⟩, ⟨.polynomial 70, [71, 22, 62], ⟨136, true, (19317/62500)⟩⟩, ⟨.polynomial 9, [35, 38, 89, 13, 57], ⟨29, true, (13561/100000)⟩⟩, ⟨.polynomial 84, [42, 78, 10, 8, 57], ⟨237, true, (2214/15625)⟩⟩, ⟨.polynomial 73, [83, 15, 11, 34, 56], ⟨234, true, (129363/1000000)⟩⟩, ⟨.polynomial 74, [84, 42, 12, 4, 52], ⟨235, true, (49011/250000)⟩⟩]
def state54 : List Endpoint := [⟨235, true, (49011/250000)⟩, ⟨234, true, (129363/1000000)⟩, ⟨237, true, (2214/15625)⟩, ⟨29, true, (13561/100000)⟩, ⟨136, true, (19317/62500)⟩, ⟨358, true, (31063/100000)⟩, ⟨347, true, (62859/200000)⟩, ⟨345, true, (288243/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 85, [16, 83, 91, 12, 65], ⟨456, true, (1941/20000)⟩⟩, ⟨.polynomial 14, [16, 84, 92, 85, 66], ⟨146, true, (75917/500000)⟩⟩, ⟨.polynomial 15, [3, 0, 85, 82, 63], ⟨346, true, (98247/1000000)⟩⟩, ⟨.polynomial 86, [86, 29, 20, 75, 13], ⟨469, true, (1093/6250)⟩⟩, ⟨.polynomial 16, [11, 73, 82, 77, 56], ⟨359, true, (50959/200000)⟩⟩, ⟨.polynomial 19, [85, 74, 51, 79, 40], ⟨149, true, (161343/1000000)⟩⟩, ⟨.polynomial 78, [17, 55, 87, 47, 15], ⟨127, true, (123557/1000000)⟩⟩, ⟨.polynomial 79, [10, 1, 94, 24, 70], ⟨129, true, (557/5000)⟩⟩]
def state55 : List Endpoint := [⟨129, true, (557/5000)⟩, ⟨127, true, (123557/1000000)⟩, ⟨149, true, (161343/1000000)⟩, ⟨359, true, (50959/200000)⟩, ⟨469, true, (1093/6250)⟩, ⟨346, true, (98247/1000000)⟩, ⟨146, true, (75917/500000)⟩, ⟨456, true, (1941/20000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [6, 89, 75, 25, 80, 0, 46], ⟨147, true, (30751/200000)⟩⟩, ⟨.polynomial 28, [48, 86, 92, 101, 100, 9, 66], ⟨26, true, (759/3125)⟩⟩, ⟨.polynomial 88, [49, 86, 25, 12, 103, 16, 71], ⟨37, true, (35603/250000)⟩⟩, ⟨.polynomial 30, [12, 40, 28, 88, 24, 10, 67], ⟨256, true, (9363/62500)⟩⟩, ⟨.polynomial 80, [51, 61, 27, 93, 105, 38, 73], ⟨79, true, (1013/8000)⟩⟩, ⟨.polynomial 36, [3, 104, 96], ⟨24, true, (5361/12500)⟩⟩, ⟨.polynomial 39, [104, 38, 5], ⟨14, true, (14943/40000)⟩⟩, ⟨.polynomial 43, [17, 96, 90], ⟨239, true, (20481/62500)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (20481/62500)⟩, ⟨14, true, (14943/40000)⟩, ⟨24, true, (5361/12500)⟩, ⟨79, true, (1013/8000)⟩, ⟨256, true, (9363/62500)⟩, ⟨37, true, (35603/250000)⟩, ⟨26, true, (759/3125)⟩, ⟨147, true, (30751/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨239, true, (20481/62500)⟩, ⟨14, true, (14943/40000)⟩, ⟨24, true, (5361/12500)⟩, ⟨79, true, (1013/8000)⟩, ⟨256, true, (9363/62500)⟩, ⟨37, true, (35603/250000)⟩, ⟨26, true, (759/3125)⟩, ⟨147, true, (30751/200000)⟩, ⟨129, true, (557/5000)⟩, ⟨127, true, (123557/1000000)⟩, ⟨149, true, (161343/1000000)⟩, ⟨359, true, (50959/200000)⟩, ⟨469, true, (1093/6250)⟩, ⟨346, true, (98247/1000000)⟩, ⟨456, true, (1941/20000)⟩, ⟨234, true, (129363/1000000)⟩, ⟨136, true, (19317/62500)⟩, ⟨358, true, (31063/100000)⟩, ⟨259, true, (325069/1000000)⟩, ⟨247, false, (65753/125000)⟩, ⟨247, true, (340607/1000000)⟩, ⟨16, true, (15641/50000)⟩, ⟨45, true, (42831/125000)⟩, ⟨249, true, (184003/250000)⟩, ⟨236, true, (2331/20000)⟩, ⟨157, true, (5099/40000)⟩, ⟨679, true, (68081/500000)⟩, ⟨267, true, (154607/1000000)⟩, ⟨579, true, (139069/1000000)⟩, ⟨479, true, (253143/1000000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨125, false, (191737738513/250000000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨245, false, (63986333757/100000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 24, 26, 27, 30, 32, 33, 34, 35, 38, 39, 41, 42, 62, 65, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 44, [61, 4, 14], ⟨245, true, (169929/500000)⟩⟩, ⟨.polynomial 89, [62, 40, 13], ⟨269, false, (604287/1000000)⟩⟩, ⟨.polynomial 46, [11, 29, 47], ⟨126, true, (92791/250000)⟩⟩, ⟨.polynomial 47, [16, 58, 17], ⟨345, true, (288297/1000000)⟩⟩, ⟨.polynomial 54, [52, 23], ⟨248, true, (67769/500000)⟩⟩, ⟨.polynomial 57, [1], ⟨135, false, (711703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [50, 67, 75, 12, 28, 5], ⟨456, true, (24269/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [51, 68, 76, 13, 8, 69], ⟨146, true, (75923/500000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (75923/500000)⟩, ⟨456, true, (24269/250000)⟩, ⟨135, false, (711703/1000000)⟩, ⟨248, true, (67769/500000)⟩, ⟨345, true, (288297/1000000)⟩, ⟨126, true, (92791/250000)⟩, ⟨269, false, (604287/1000000)⟩, ⟨245, true, (169929/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 61, 11, 13, 30, 4, 59], ⟨457, true, (31341/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [50, 2, 13, 70, 72, 66, 26], ⟨368, true, (124631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [50, 2, 7, 71, 25, 68], ⟨346, true, (98249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [30, 61, 38, 72, 29, 62, 39], ⟨569, true, (71087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [51, 41, 71, 32, 27, 12], ⟨237, true, (141769/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [51, 38, 22, 73, 37, 68, 29], ⟨367, true, (24623/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [46, 59, 41, 23, 37, 24, 26], ⟨479, true, (253223/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [47, 60, 42, 24, 33, 62, 3], ⟨579, true, (69553/500000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (69553/500000)⟩, ⟨479, true, (253223/1000000)⟩, ⟨367, true, (24623/200000)⟩, ⟨237, true, (141769/1000000)⟩, ⟨569, true, (71087/500000)⟩, ⟨346, true, (98249/1000000)⟩, ⟨368, true, (124631/1000000)⟩, ⟨457, true, (31341/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [14, 42, 75, 43, 87, 37, 81], ⟨17, true, (12683/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [53, 10, 72, 6, 4, 37, 77], ⟨267, true, (38677/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [54, 11, 73, 7, 71, 3, 2], ⟨679, true, (13619/100000)⟩⟩, ⟨.polynomial 58, [69, 0], ⟨249, true, (18401/25000)⟩⟩, ⟨.polynomial 59, [88, 87, 11], ⟨45, true, (68541/200000)⟩⟩, ⟨.polynomial 60, [89, 4, 28], ⟨14, true, (74717/200000)⟩⟩, ⟨.polynomial 62, [5, 86, 67], ⟨16, true, (31283/100000)⟩⟩, ⟨.polynomial 63, [10, 82, 76], ⟨239, true, (327769/1000000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (327769/1000000)⟩, ⟨16, true, (31283/100000)⟩, ⟨14, true, (74717/200000)⟩, ⟨45, true, (68541/200000)⟩, ⟨249, true, (18401/25000)⟩, ⟨679, true, (13619/100000)⟩, ⟨267, true, (38677/250000)⟩, ⟨17, true, (12683/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨239, true, (327769/1000000)⟩, ⟨16, true, (31283/100000)⟩, ⟨14, true, (74717/200000)⟩, ⟨45, true, (68541/200000)⟩, ⟨249, true, (18401/25000)⟩, ⟨679, true, (13619/100000)⟩, ⟨267, true, (38677/250000)⟩, ⟨579, true, (69553/500000)⟩, ⟨479, true, (253223/1000000)⟩, ⟨367, true, (24623/200000)⟩, ⟨569, true, (71087/500000)⟩, ⟨346, true, (98249/1000000)⟩, ⟨368, true, (124631/1000000)⟩, ⟨456, true, (24269/250000)⟩, ⟨135, false, (711703/1000000)⟩, ⟨248, true, (67769/500000)⟩, ⟨269, false, (604287/1000000)⟩, ⟨24, true, (5361/12500)⟩, ⟨256, true, (9363/62500)⟩, ⟨147, true, (30751/200000)⟩, ⟨129, true, (557/5000)⟩, ⟨359, true, (50959/200000)⟩, ⟨234, true, (129363/1000000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨39, false, (376315409111/500000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (110023/200000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 17, 18, 19, 22, 26, 28, 31, 32, 35, 39, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 83, [51, 18, 13], ⟨245, true, (84971/250000)⟩⟩, ⟨.polynomial 64, [52, 7, 42], ⟨247, true, (85177/250000)⟩⟩, ⟨.polynomial 65, [33, 51, 10], ⟨247, false, (65743/125000)⟩⟩, ⟨.polynomial 65, [34, 1, 52], ⟨479, false, (438459/1000000)⟩⟩, ⟨.polynomial 66, [54, 53, 11], ⟨259, true, (162553/500000)⟩⟩, ⟨.polynomial 67, [16, 51, 18], ⟨345, true, (11533/40000)⟩⟩, ⟨.polynomial 68, [17, 15, 47], ⟨347, true, (78591/250000)⟩⟩, ⟨.polynomial 69, [53, 19, 44], ⟨358, true, (310631/1000000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (310631/1000000)⟩, ⟨347, true, (78591/250000)⟩, ⟨345, true, (11533/40000)⟩, ⟨259, true, (162553/500000)⟩, ⟨479, false, (438459/1000000)⟩, ⟨247, false, (65743/125000)⟩, ⟨247, true, (85177/250000)⟩, ⟨245, true, (84971/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 9, [25, 28, 69, 12, 40], ⟨29, true, (67823/500000)⟩⟩, ⟨.polynomial 84, [31, 58, 9, 7, 40], ⟨237, true, (28367/200000)⟩⟩, ⟨.polynomial 73, [63, 14, 10, 25, 40], ⟨234, true, (129421/1000000)⟩⟩, ⟨.polynomial 74, [64, 32, 11, 3, 38], ⟨235, true, (196161/1000000)⟩⟩, ⟨.polynomial 85, [15, 63, 71, 11, 47], ⟨456, true, (1517/15625)⟩⟩, ⟨.polynomial 14, [15, 64, 72, 65, 48], ⟨146, true, (18981/125000)⟩⟩, ⟨.polynomial 15, [3, 0, 65, 62, 46], ⟨346, true, (4913/50000)⟩⟩, ⟨.polynomial 86, [66, 23, 19, 56, 12], ⟨469, true, (87463/500000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (87463/500000)⟩, ⟨346, true, (4913/50000)⟩, ⟨146, true, (18981/125000)⟩, ⟨456, true, (1517/15625)⟩, ⟨235, true, (196161/1000000)⟩, ⟨234, true, (129421/1000000)⟩, ⟨237, true, (28367/200000)⟩, ⟨29, true, (67823/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 16, [10, 54, 63, 58, 42], ⟨359, true, (12741/50000)⟩⟩, ⟨.polynomial 19, [65, 55, 40, 60, 31], ⟨149, true, (16137/100000)⟩⟩, ⟨.polynomial 78, [16, 42, 67, 37, 14], ⟨127, true, (123631/1000000)⟩⟩, ⟨.polynomial 79, [10, 1, 74, 23, 52], ⟨129, true, (22283/200000)⟩⟩, ⟨.polynomial 27, [6, 69, 56, 24, 61, 0, 36], ⟨147, true, (153793/1000000)⟩⟩, ⟨.polynomial 28, [38, 67, 72, 81, 80, 9, 50], ⟨26, true, (242927/1000000)⟩⟩, ⟨.polynomial 88, [39, 67, 24, 12, 83, 15, 54], ⟨37, true, (142509/1000000)⟩⟩, ⟨.polynomial 30, [12, 33, 27, 69, 23, 10, 51], ⟨256, true, (149873/1000000)⟩⟩]
def state62 : List Endpoint := [⟨256, true, (149873/1000000)⟩, ⟨37, true, (142509/1000000)⟩, ⟨26, true, (242927/1000000)⟩, ⟨147, true, (153793/1000000)⟩, ⟨129, true, (22283/200000)⟩, ⟨127, true, (123631/1000000)⟩, ⟨149, true, (16137/100000)⟩, ⟨359, true, (12741/50000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 80, [41, 48, 26, 73, 85, 32, 56], ⟨79, true, (6333/50000)⟩⟩, ⟨.polynomial 36, [3, 84, 76], ⟨24, true, (428927/1000000)⟩⟩, ⟨.polynomial 43, [16, 75, 70], ⟨239, true, (65567/200000)⟩⟩, ⟨.polynomial 44, [78, 3, 14], ⟨245, true, (339961/1000000)⟩⟩, ⟨.polynomial 89, [79, 59, 12], ⟨269, false, (604241/1000000)⟩⟩, ⟨.polynomial 47, [14, 75, 16], ⟨345, true, (72087/250000)⟩⟩, ⟨.polynomial 54, [69, 27], ⟨248, true, (3389/25000)⟩⟩, ⟨.polynomial 57, [1], ⟨135, false, (177913/250000)⟩⟩]
def state63 : List Endpoint := [⟨135, false, (177913/250000)⟩, ⟨248, true, (3389/25000)⟩, ⟨345, true, (72087/250000)⟩, ⟨269, false, (604241/1000000)⟩, ⟨245, true, (339961/1000000)⟩, ⟨239, true, (65567/200000)⟩, ⟨24, true, (428927/1000000)⟩, ⟨79, true, (6333/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [67, 83, 91, 10, 35, 4], ⟨456, true, (97099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [67, 77, 8, 10, 36, 3, 75], ⟨457, true, (15673/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [31, 75, 40, 85, 29, 76, 41], ⟨569, true, (71097/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [66, 43, 84, 33, 24, 8], ⟨237, true, (141867/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [61, 72, 42, 17, 40, 18, 20], ⟨479, true, (31657/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [62, 73, 43, 18, 32, 75, 2], ⟨579, true, (69561/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [9, 43, 87, 44, 99, 39, 93], ⟨17, true, (63417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [68, 6, 85, 24, 3, 37, 89], ⟨267, true, (154753/1000000)⟩⟩]
def state64 : List Endpoint := [⟨267, true, (154753/1000000)⟩, ⟨17, true, (63417/500000)⟩, ⟨579, true, (69561/500000)⟩, ⟨479, true, (31657/125000)⟩, ⟨237, true, (141867/1000000)⟩, ⟨569, true, (71097/500000)⟩, ⟨457, true, (15673/100000)⟩, ⟨456, true, (97099/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨267, true, (154753/1000000)⟩, ⟨17, true, (63417/500000)⟩, ⟨579, true, (69561/500000)⟩, ⟨479, true, (31657/125000)⟩, ⟨237, true, (141867/1000000)⟩, ⟨569, true, (71097/500000)⟩, ⟨457, true, (15673/100000)⟩, ⟨456, true, (97099/1000000)⟩, ⟨135, false, (177913/250000)⟩, ⟨248, true, (3389/25000)⟩, ⟨269, false, (604241/1000000)⟩, ⟨24, true, (428927/1000000)⟩, ⟨256, true, (149873/1000000)⟩, ⟨147, true, (153793/1000000)⟩, ⟨129, true, (22283/200000)⟩, ⟨359, true, (12741/50000)⟩, ⟨346, true, (4913/50000)⟩, ⟨234, true, (129421/1000000)⟩, ⟨358, true, (310631/1000000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨179, true, (117133/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨389, false, (159958761169/250000000000)⟩, ⟨349, false, (395914135891/500000000000)⟩, ⟨345, false, (89977/200000)⟩, ⟨289, false, (872167/1000000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (110023/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 16, 19, 20, 23, 25, 29, 32, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [24, 7, 38, 16, 37, 3, 2], ⟨679, true, (136201/1000000)⟩⟩, ⟨.polynomial 58, [35, 0], ⟨249, true, (736051/1000000)⟩⟩, ⟨.polynomial 59, [51, 50, 8], ⟨45, true, (34273/100000)⟩⟩, ⟨.polynomial 60, [52, 4, 16], ⟨14, true, (373627/1000000)⟩⟩, ⟨.polynomial 62, [5, 49, 34], ⟨16, true, (156417/500000)⟩⟩, ⟨.polynomial 63, [9, 45, 42], ⟨239, true, (327867/1000000)⟩⟩, ⟨.polynomial 83, [48, 18, 13], ⟨245, true, (84993/250000)⟩⟩, ⟨.polynomial 64, [49, 7, 41], ⟨247, true, (340753/1000000)⟩⟩]
def state65 : List Endpoint := [⟨247, true, (340753/1000000)⟩, ⟨245, true, (84993/250000)⟩, ⟨239, true, (327867/1000000)⟩, ⟨16, true, (156417/500000)⟩, ⟨14, true, (373627/1000000)⟩, ⟨45, true, (34273/100000)⟩, ⟨249, true, (736051/1000000)⟩, ⟨679, true, (136201/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [34, 48, 11], ⟨247, false, (525911/1000000)⟩⟩, ⟨.polynomial 65, [35, 1, 49], ⟨479, false, (219207/500000)⟩⟩, ⟨.polynomial 66, [51, 50, 12], ⟨259, true, (162561/500000)⟩⟩, ⟨.polynomial 9, [22, 25, 63, 9, 38], ⟨29, true, (135661/1000000)⟩⟩, ⟨.polynomial 84, [29, 52, 6, 4, 38], ⟨237, true, (17737/125000)⟩⟩, ⟨.polynomial 73, [57, 11, 7, 22, 38], ⟨234, true, (25889/200000)⟩⟩, ⟨.polynomial 74, [58, 29, 8, 32, 36], ⟨235, true, (49053/250000)⟩⟩, ⟨.polynomial 85, [12, 57, 65, 8, 44], ⟨456, true, (6069/62500)⟩⟩]
def state66 : List Endpoint := [⟨456, true, (6069/62500)⟩, ⟨235, true, (49053/250000)⟩, ⟨234, true, (25889/200000)⟩, ⟨237, true, (17737/125000)⟩, ⟨29, true, (135661/1000000)⟩, ⟨259, true, (162561/500000)⟩, ⟨479, false, (219207/500000)⟩, ⟨247, false, (525911/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 14, [12, 58, 66, 59, 45], ⟨146, true, (75927/500000)⟩⟩, ⟨.polynomial 15, [3, 0, 59, 56, 44], ⟨346, true, (19653/200000)⟩⟩, ⟨.polynomial 86, [60, 21, 16, 52, 9], ⟨469, true, (34989/200000)⟩⟩, ⟨.polynomial 19, [58, 50, 38, 55, 27], ⟨149, true, (80691/500000)⟩⟩, ⟨.polynomial 78, [12, 40, 60, 33, 10], ⟨127, true, (7729/62500)⟩⟩, ⟨.polynomial 79, [9, 1, 67, 19, 49], ⟨129, true, (111421/1000000)⟩⟩, ⟨.polynomial 27, [5, 62, 52, 20, 56, 0, 32], ⟨147, true, (9613/62500)⟩⟩, ⟨.polynomial 28, [34, 61, 65, 74, 73, 8, 47], ⟨26, true, (242947/1000000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (242947/1000000)⟩, ⟨147, true, (9613/62500)⟩, ⟨129, true, (111421/1000000)⟩, ⟨127, true, (7729/62500)⟩, ⟨149, true, (80691/500000)⟩, ⟨469, true, (34989/200000)⟩, ⟨346, true, (19653/200000)⟩, ⟨146, true, (75927/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 30, [10, 29, 22, 62, 18, 8, 47], ⟨256, true, (149901/1000000)⟩⟩, ⟨.polynomial 36, [1, 75, 67], ⟨24, true, (428947/1000000)⟩⟩, ⟨.polynomial 39, [75, 27, 3], ⟨14, true, (186821/500000)⟩⟩, ⟨.polynomial 43, [14, 67, 64], ⟨239, true, (40987/125000)⟩⟩, ⟨.polynomial 44, [70, 3, 12], ⟨245, true, (68001/200000)⟩⟩, ⟨.polynomial 89, [71, 55, 10], ⟨269, false, (302111/500000)⟩⟩, ⟨.polynomial 47, [12, 68, 14], ⟨345, true, (288369/1000000)⟩⟩, ⟨.polynomial 57, [0], ⟨135, false, (711631/1000000)⟩⟩]
def state68 : List Endpoint := [⟨135, false, (711631/1000000)⟩, ⟨345, true, (288369/1000000)⟩, ⟨269, false, (302111/500000)⟩, ⟨245, true, (68001/200000)⟩, ⟨239, true, (40987/125000)⟩, ⟨14, true, (186821/500000)⟩, ⟨24, true, (428947/1000000)⟩, ⟨256, true, (149901/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨135, false, (711631/1000000)⟩, ⟨269, false, (302111/500000)⟩, ⟨245, true, (68001/200000)⟩, ⟨239, true, (40987/125000)⟩, ⟨14, true, (186821/500000)⟩, ⟨24, true, (428947/1000000)⟩, ⟨26, true, (242947/1000000)⟩, ⟨129, true, (111421/1000000)⟩, ⟨127, true, (7729/62500)⟩, ⟨149, true, (80691/500000)⟩, ⟨469, true, (34989/200000)⟩, ⟨346, true, (19653/200000)⟩, ⟨234, true, (25889/200000)⟩, ⟨259, true, (162561/500000)⟩, ⟨247, false, (525911/1000000)⟩, ⟨247, true, (340753/1000000)⟩, ⟨16, true, (156417/500000)⟩, ⟨45, true, (34273/100000)⟩, ⟨249, true, (736051/1000000)⟩, ⟨679, true, (136201/1000000)⟩, ⟨267, true, (154753/1000000)⟩, ⟨579, true, (69561/500000)⟩, ⟨479, true, (31657/125000)⟩, ⟨358, true, (310631/1000000)⟩, ⟨139, true, (303133/1000000)⟩, ⟨126, false, (4799/8000)⟩, ⟨345, false, (89977/200000)⟩, ⟨249, false, (872167/1000000)⟩, ⟨124, false, (856850634501/1000000000000)⟩, ⟨49, false, (810847884123/1000000000000)⟩, ⟨24, false, (653846491461/1000000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (33190772069/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 18, 21, 23, 24, 27, 29, 30, 31, 32, 34, 35, 50, 51, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 84, 85] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [30, 43, 49, 6, 17, 2], ⟨456, true, (24277/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [31, 44, 50, 7, 5, 45], ⟨146, true, (9491/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [16, 37, 22, 45, 15, 38, 23], ⟨569, true, (142203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [30, 25, 44, 18, 15, 6], ⟨237, true, (14191/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [29, 35, 24, 12, 22, 13, 14], ⟨479, true, (25327/100000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [30, 36, 25, 13, 18, 37, 2], ⟨579, true, (139129/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [7, 25, 47, 26, 56, 22, 52], ⟨17, true, (31709/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [33, 6, 46, 18, 3, 22, 49], ⟨267, true, (38693/250000)⟩⟩]
def state69 : List Endpoint := [⟨267, true, (38693/250000)⟩, ⟨17, true, (31709/250000)⟩, ⟨579, true, (139129/1000000)⟩, ⟨479, true, (25327/100000)⟩, ⟨237, true, (14191/100000)⟩, ⟨569, true, (142203/1000000)⟩, ⟨146, true, (9491/62500)⟩, ⟨456, true, (24277/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [34, 7, 47, 19, 46, 3, 2], ⟨679, true, (68103/500000)⟩⟩, ⟨.polynomial 58, [44, 0], ⟨249, true, (92007/125000)⟩⟩, ⟨.polynomial 63, [6, 51, 48], ⟨239, true, (32791/100000)⟩⟩, ⟨.polynomial 64, [54, 3, 46], ⟨247, true, (85193/250000)⟩⟩, ⟨.polynomial 9, [17, 19, 62, 2, 40], ⟨29, true, (135667/1000000)⟩⟩, ⟨.polynomial 84, [25, 54, 2, 1, 40], ⟨237, true, (141923/1000000)⟩⟩, ⟨.polynomial 19, [54, 46, 38, 51, 14], ⟨149, true, (161387/1000000)⟩⟩, ⟨.polynomial 79, [2, 0, 61, 5, 44], ⟨129, true, (1741/15625)⟩⟩]
def state70 : List Endpoint := [⟨129, true, (1741/15625)⟩, ⟨149, true, (161387/1000000)⟩, ⟨237, true, (141923/1000000)⟩, ⟨29, true, (135667/1000000)⟩, ⟨247, true, (85193/250000)⟩, ⟨239, true, (32791/100000)⟩, ⟨249, true, (92007/125000)⟩, ⟨679, true, (68103/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨129, true, (1741/15625)⟩, ⟨237, true, (141923/1000000)⟩, ⟨249, true, (92007/125000)⟩, ⟨17, true, (31709/250000)⟩, ⟨146, true, (9491/62500)⟩, ⟨269, false, (302111/500000)⟩, ⟨358, true, (310631/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 2, 6, 9, 14, 17, 39, 47, 48, 49, 50, 51, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 27, [4, 15, 7, 2, 11, 0, 5], ⟨147, true, (76907/500000)⟩⟩, ⟨.polynomial 39, [22, 4, 0], ⟨14, true, (7473/20000)⟩⟩, ⟨.polynomial 43, [3, 17, 14], ⟨239, true, (327923/1000000)⟩⟩]
def state71 : List Endpoint := [⟨239, true, (327923/1000000)⟩, ⟨14, true, (7473/20000)⟩, ⟨147, true, (76907/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-7473/20000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-327923/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-92007/125000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-310631/1000000),[])]
def factor10 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-76907/500000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor30 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (7473/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((7473/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (327923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((327923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (92007/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((92007/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (310631/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((310631/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (76907/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((76907/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((140673/1000000),(486799/1000000)), ((2022/15625),(233519/500000)), ((562971/1000000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((562971/1000000),(790127/1000000)), ((605527/1000000),(859327/1000000)), ((130507/200000),(858083/1000000)), ((365831/1000000),(65717/100000)), ((222023/1000000),(140009/250000)), ((32643/100000),(692049/1000000)), ((435083/500000),1), ((140673/1000000),(218281/500000)), ((2022/15625),(185077/500000)), ((211273/250000),1)]

def box0 : Box := [((6819/50000),(61263/125000)), ((127857/1000000),(120457/250000)), ((110023/200000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((570953/1000000),(431877/500000)), ((637073/1000000),(864203/1000000)), ((329869/1000000),(681207/1000000)), ((110083/500000),(291563/500000)), ((318731/1000000),(354577/500000)), ((853829/1000000),1), ((2131/15625),(111179/250000)), ((127857/1000000),(375237/1000000)), ((104481/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(6819/50000)⟩, ⟨1,1,true,(127857/1000000)⟩, ⟨2,11,false,(111179/250000)⟩, ⟨3,0,false,(61263/125000)⟩, ⟨4,12,true,(127857/1000000)⟩, ⟨5,11,true,(2131/15625)⟩, ⟨6,1,false,(120457/250000)⟩, ⟨7,12,false,(375237/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6819/50000),(61263/125000)), ((127857/1000000),(120457/250000)), ((110023/200000),(160179/200000)), ((277587/500000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((586367/1000000),(13494/15625)), ((637073/1000000),(861889/1000000)), ((329869/1000000),(672679/1000000)), ((110083/500000),(291563/500000)), ((318731/1000000),(354577/500000)), ((430373/500000),1), ((2131/15625),(111179/250000)), ((127857/1000000),(375237/1000000)), ((421981/500000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(421981/500000)⟩, ⟨8,5,true,(586367/1000000)⟩, ⟨9,2,false,(160179/200000)⟩, ⟨9,10,true,(430373/500000)⟩, ⟨10,3,true,(277587/500000)⟩, ⟨11,5,false,(13494/15625)⟩, ⟨12,6,false,(861889/1000000)⟩, ⟨13,7,false,(672679/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6819/50000),(61263/125000)), ((127857/1000000),(120457/250000)), ((110023/200000),(160179/200000)), ((277587/500000),(809751/1000000)), ((110023/200000),(809751/1000000)), ((586367/1000000),(13494/15625)), ((128623/200000),(861889/1000000)), ((345807/1000000),(134521/200000)), ((220857/1000000),(571011/1000000)), ((20099/62500),(697943/1000000)), ((430373/500000),1), ((2131/15625),(111179/250000)), ((127857/1000000),(375237/1000000)), ((421981/500000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(35347/50000)⟩, ⟨15,9,false,(697943/1000000)⟩, ⟨16,7,false,(134521/200000)⟩, ⟨17,9,true,(20099/62500)⟩, ⟨18,7,true,(345807/1000000)⟩, ⟨19,8,true,(220857/1000000)⟩, ⟨20,6,true,(128623/200000)⟩, ⟨21,8,false,(571011/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((138179/1000000),(61263/125000)), ((32129/250000),(120457/250000)), ((110023/200000),(160179/200000)), ((277587/500000),(160179/200000)), ((277587/500000),(160179/200000)), ((586367/1000000),(861821/1000000)), ((128623/200000),(861889/1000000)), ((345807/1000000),(134521/200000)), ((220857/1000000),(571011/1000000)), ((20099/62500),(697943/1000000)), ((430373/500000),1), ((138179/1000000),(111179/250000)), ((32129/250000),(375237/1000000)), ((421981/500000),1)]
def cutGroup3 : List Cut := [⟨22,4,false,(160179/200000)⟩, ⟨23,0,true,(138179/1000000)⟩, ⟨24,11,true,(138179/1000000)⟩, ⟨25,5,false,(861821/1000000)⟩, ⟨26,12,true,(32129/250000)⟩, ⟨27,1,true,(32129/250000)⟩, ⟨28,3,false,(160179/200000)⟩, ⟨28,4,true,(277587/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((69157/500000),(488171/1000000)), ((6427/50000),(118243/250000)), ((277587/500000),(160179/200000)), ((277587/500000),(160179/200000)), ((277587/500000),(160179/200000)), ((586367/1000000),(861821/1000000)), ((128623/200000),(861889/1000000)), ((345807/1000000),(134521/200000)), ((220857/1000000),(571011/1000000)), ((20099/62500),(697943/1000000)), ((430373/500000),1), ((138319/1000000),(440357/1000000)), ((6427/50000),(375237/1000000)), ((421981/500000),1)]
def cutGroup4 : List Cut := [⟨29,2,true,(277587/500000)⟩, ⟨0,0,true,(69157/500000)⟩, ⟨1,1,true,(6427/50000)⟩, ⟨2,11,false,(440357/1000000)⟩, ⟨3,0,false,(488171/1000000)⟩, ⟨4,12,true,(6427/50000)⟩, ⟨5,11,true,(138319/1000000)⟩, ⟨6,1,false,(118243/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((69157/500000),(488171/1000000)), ((6427/50000),(118243/250000)), ((277587/500000),(794961/1000000)), ((111907/200000),(160179/200000)), ((277587/500000),(160179/200000)), ((149517/250000),(861681/1000000)), ((128623/200000),(859639/1000000)), ((345807/1000000),(134521/200000)), ((220857/1000000),(571011/1000000)), ((20099/62500),(697943/1000000)), ((173161/200000),1), ((138319/1000000),(440357/1000000)), ((6427/50000),(74487/200000)), ((844623/1000000),1)]
def cutGroup5 : List Cut := [⟨7,12,false,(74487/200000)⟩, ⟨7,13,true,(844623/1000000)⟩, ⟨8,5,true,(149517/250000)⟩, ⟨9,2,false,(794961/1000000)⟩, ⟨9,10,true,(173161/200000)⟩, ⟨10,3,true,(111907/200000)⟩, ⟨11,5,false,(861681/1000000)⟩, ⟨12,6,false,(859639/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((69157/500000),(488171/1000000)), ((6427/50000),(118243/250000)), ((277587/500000),(794961/1000000)), ((111907/200000),(160179/200000)), ((277587/500000),(794961/1000000)), ((149517/250000),(861681/1000000)), ((324087/500000),(859639/1000000)), ((178549/500000),(662987/1000000)), ((11077/50000),(282459/500000)), ((324343/1000000),(347221/500000)), ((173161/200000),1), ((138319/1000000),(440357/1000000)), ((6427/50000),(74487/200000)), ((844623/1000000),1)]
def cutGroup6 : List Cut := [⟨13,7,false,(662987/1000000)⟩, ⟨15,9,false,(347221/500000)⟩, ⟨17,9,true,(324343/1000000)⟩, ⟨18,7,true,(178549/500000)⟩, ⟨19,8,true,(11077/50000)⟩, ⟨20,6,true,(324087/500000)⟩, ⟨21,8,false,(282459/500000)⟩, ⟨22,4,false,(794961/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((139551/1000000),(488171/1000000)), ((25801/200000),(118243/250000)), ((111907/200000),(794961/1000000)), ((111907/200000),(794961/1000000)), ((111907/200000),(794961/1000000)), ((149517/250000),(860449/1000000)), ((324087/500000),(859639/1000000)), ((178549/500000),(662987/1000000)), ((11077/50000),(282459/500000)), ((324343/1000000),(347221/500000)), ((173161/200000),1), ((139551/1000000),(440357/1000000)), ((25801/200000),(74487/200000)), ((844623/1000000),1)]
def cutGroup7 : List Cut := [⟨23,0,true,(139551/1000000)⟩, ⟨24,11,true,(139551/1000000)⟩, ⟨25,5,false,(860449/1000000)⟩, ⟨26,12,true,(25801/200000)⟩, ⟨27,1,true,(25801/200000)⟩, ⟨28,3,false,(794961/1000000)⟩, ⟨28,4,true,(111907/200000)⟩, ⟨29,2,true,(111907/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2182/15625),(486799/1000000)), ((129023/1000000),(233519/500000)), ((111907/200000),(794961/1000000)), ((111907/200000),(794961/1000000)), ((111907/200000),(794961/1000000)), ((149517/250000),(860449/1000000)), ((324087/500000),(859639/1000000)), ((178549/500000),(662987/1000000)), ((11077/50000),(282459/500000)), ((324343/1000000),(347221/500000)), ((173161/200000),1), ((34913/250000),(436953/1000000)), ((129023/1000000),(185077/500000)), ((844623/1000000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(2182/15625)⟩, ⟨1,1,true,(129023/1000000)⟩, ⟨2,11,false,(436953/1000000)⟩, ⟨3,0,false,(486799/1000000)⟩, ⟨4,12,true,(129023/1000000)⟩, ⟨5,11,true,(34913/250000)⟩, ⟨6,1,false,(233519/500000)⟩, ⟨7,12,false,(185077/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2182/15625),(486799/1000000)), ((129023/1000000),(233519/500000)), ((111907/200000),(790127/1000000)), ((562971/1000000),(794961/1000000)), ((111907/200000),(794961/1000000)), ((605527/1000000),(215087/250000)), ((324087/500000),(858083/1000000)), ((178549/500000),(662987/1000000)), ((11077/50000),(282459/500000)), ((324343/1000000),(347221/500000)), ((435083/500000),1), ((34913/250000),(218281/500000)), ((129023/1000000),(185077/500000)), ((211273/250000),1)]
def cutGroup9 : List Cut := [⟨7,13,true,(211273/250000)⟩, ⟨8,5,true,(605527/1000000)⟩, ⟨9,2,false,(790127/1000000)⟩, ⟨9,10,true,(435083/500000)⟩, ⟨10,3,true,(562971/1000000)⟩, ⟨11,5,false,(215087/250000)⟩, ⟨12,6,false,(858083/1000000)⟩, ⟨30,11,false,(218281/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2182/15625),(486799/1000000)), ((129023/1000000),(233519/500000)), ((111907/200000),(790127/1000000)), ((562971/1000000),(794961/1000000)), ((111907/200000),(790127/1000000)), ((605527/1000000),(215087/250000)), ((130507/200000),(858083/1000000)), ((365831/1000000),(65717/100000)), ((222023/1000000),(140009/250000)), ((32643/100000),(692049/1000000)), ((435083/500000),1), ((34913/250000),(218281/500000)), ((129023/1000000),(185077/500000)), ((211273/250000),1)]
def cutGroup10 : List Cut := [⟨13,7,false,(65717/100000)⟩, ⟨15,9,false,(692049/1000000)⟩, ⟨17,9,true,(32643/100000)⟩, ⟨18,7,true,(365831/1000000)⟩, ⟨19,8,true,(222023/1000000)⟩, ⟨20,6,true,(130507/200000)⟩, ⟨21,8,false,(140009/250000)⟩, ⟨22,4,false,(790127/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,0,true,(140673/1000000)⟩, ⟨24,11,true,(140673/1000000)⟩, ⟨25,5,false,(859327/1000000)⟩, ⟨26,12,true,(2022/15625)⟩, ⟨27,1,true,(2022/15625)⟩, ⟨28,3,false,(790127/1000000)⟩, ⟨28,4,true,(562971/1000000)⟩, ⟨29,2,true,(562971/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact coordinate_bounds p hbox hs hstate71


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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmppmpmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR
  exact Stage1.phaseOne_box p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.BoundsRmmmppmpmmp
