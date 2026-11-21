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

/-! The scalar contradiction of the RE/HA route Rmmmppmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (5,7,3) true, Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (1,6,8) false, Bracket.fact (7,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) false] ++ base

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (1,6,8) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .hull 4, .central false, .hull 2, false, false⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,8) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 3, .central false, .hull 2, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((411273663349/627500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨145, false, (23201/50000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨138, false, (4302351323251/6275000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26189858473/31500500000)⟩, ⟨29, false, (33492287/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨34, true, (216226336651/627500000000)⟩, ⟨26, true, (3129938467/31500500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (43856463827/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43856463827/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (96769357/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((96769357/251000000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (26189858473/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26189858473/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (33492287/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((33492287/62750000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,6⟩
def clause : Clause := [[(1,[24, 146]), (-1,[14, 246]), (-1,[46, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(-1,[568, 249]), (1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (-1,[467, 129]), (1,[147, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (-1,[568, 134]), (-1,[468, 135]), (1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (-1,[568, 347]), (-1,[468, 357]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 5 8
def clause : Clause := [[(-1,[245, 389]), (-1,[458, 239]), (1,[258, 349]), (-1,[248, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 5 7 8
def clause : Clause := [[(-1,[457, 389]), (1,[578, 349]), (-1,[478, 359]), (-1,[458, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (1,[489, 256]), (-1,[289, 456]), (-1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (-1,[46, 258]), (1,[26, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 8 2 3 4 9
def clause : Clause := [[(-1,[234, 589]), (1,[349, 258]), (-1,[249, 358]), (-1,[239, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 8 2 4 6 7
def clause : Clause := [[(-1,[246, 578]), (-1,[467, 258]), (1,[267, 458]), (-1,[247, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 2 4 7 9
def clause : Clause := [[(-1,[247, 169]), (1,[479, 126]), (-1,[279, 146]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 9 3 4 5 6
def clause : Clause := [[(1,[345, 169]), (-1,[456, 139]), (-1,[356, 149]), (-1,[346, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(-1,[34, 568]), (1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (-1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 3 4 5 7
def clause : Clause := [[(1,[345, 678]), (-1,[457, 368]), (-1,[357, 468]), (-1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (7,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (1,[(4,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (1,[126, 147]), (-1,[127, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 7 9 2 3 4 5
def clause : Clause := [[(-1,[234, 579]), (-1,[345, 279]), (-1,[245, 379]), (1,[235, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (0,1,9,5,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(-1,[246, 479]), (1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 4 5 6 7 8
def clause : Clause := [[(-1,[567, 348]), (1,[678, 345]), (-1,[578, 346]), (-1,[568, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 7 0 2 4 1
def clause : Clause := [[(-1,[24, 137]), (1,[124, 37]), (-1,[14, 237]), (-1,[12, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 9 2 5 6 8
def clause : Clause := [[(1,[256, 489]), (-1,[568, 249]), (-1,[268, 459]), (-1,[258, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 5 6 2 3 4 8
def clause : Clause := [[(-1,[234, 568]), (-1,[348, 256]), (1,[248, 356]), (-1,[238, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(-1,[234, 689]), (-1,[348, 269]), (1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(1,[134, 789]), (-1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨2,4,7,8,9⟩
def clause : Clause := [[(-1,[247, 289]), (-1,[248, 279]), (1,[249, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 7 3 5 6 8
def clause : Clause := [[(1,[356, 78]), (-1,[568, 37]), (-1,[368, 57]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(1,[145, 369]), (-1,[159, 346]), (-1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 8 3 4 5 9
def clause : Clause := [[(1,[345, 689]), (-1,[459, 368]), (-1,[359, 468]), (-1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C136

namespace C137
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 4 5 6 8 9
def clause : Clause := [[(-1,[568, 349]), (1,[689, 345]), (-1,[589, 346]), (-1,[569, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(-1,[246, 478]), (1,[247, 468]), (-1,[248, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by simpa [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have h := p.upper_area.2
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    signed_clause hs C136.terms (by simpa [C136.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 81, 66], ⟨24, true, (285361/1000000)⟩⟩, ⟨.polynomial 1, [15, 67, 41], ⟨126, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [15, 68, 38], ⟨269, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [16, 68, 63], ⟨479, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [90, 82, 89, 84, 25], ⟨37, true, (124947/1000000)⟩⟩, ⟨.polynomial 5, [95, 72, 93, 76, 32], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [5, 67, 94, 70, 20], ⟨29, true, (51957/500000)⟩⟩, ⟨.polynomial 7, [78, 69, 76, 75, 20], ⟨235, true, (29603/250000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (29603/250000)⟩, ⟨29, true, (51957/500000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (124947/1000000)⟩, ⟨479, false, (100899/200000)⟩, ⟨269, false, (138099/200000)⟩, ⟨126, false, (138099/200000)⟩, ⟨24, true, (285361/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 68, 73, 69, 21], ⟨127, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [3, 63, 79, 66, 15], ⟨234, true, (54261/500000)⟩⟩, ⟨.polynomial 9, [4, 64, 80, 67, 27], ⟨138, true, (112739/1000000)⟩⟩, ⟨.polynomial 10, [93, 77, 92, 78, 38], ⟨146, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [93, 76, 91, 78, 39], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [3, 55, 81, 67, 23], ⟨248, true, (7573/62500)⟩⟩, ⟨.polynomial 13, [0, 55, 78, 56, 14], ⟨245, true, (4599/15625)⟩⟩, ⟨.polynomial 14, [100, 57, 98, 67, 25], ⟨58, true, (75637/200000)⟩⟩]
def state1 : List Endpoint := [⟨58, true, (75637/200000)⟩, ⟨245, true, (4599/15625)⟩, ⟨248, true, (7573/62500)⟩, ⟨469, true, (131143/1000000)⟩, ⟨146, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (54261/500000)⟩, ⟨127, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 58, 1, 68, 26], ⟨258, true, (32547/250000)⟩⟩, ⟨.polynomial 16, [0, 58, 79, 59, 32], ⟨589, true, (68619/500000)⟩⟩, ⟨.polynomial 17, [76, 51, 71, 59, 22], ⟨359, true, (8167/50000)⟩⟩, ⟨.polynomial 18, [107, 58, 93, 86, 39], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 19, [77, 53, 70, 65, 27], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 20, [86, 68, 81, 76, 17], ⟨237, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [66, 106, 54, 108, 59, 107, 25], ⟨36, true, (117423/500000)⟩⟩, ⟨.polynomial 22, [55, 87, 5, 89, 54, 9, 38], ⟨689, true, (135141/1000000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (135141/1000000)⟩, ⟨36, true, (117423/500000)⟩, ⟨237, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (8167/50000)⟩, ⟨589, true, (68619/500000)⟩, ⟨258, true, (32547/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [12, 84, 54, 88, 62, 4, 21], ⟨147, true, (62113/500000)⟩⟩, ⟨.polynomial 24, [69, 14, 57, 82, 62, 78, 28], ⟨136, true, (161947/500000)⟩⟩, ⟨.polynomial 25, [11, 73, 67, 4, 88, 81, 39], ⟨357, true, (65477/500000)⟩⟩, ⟨.polynomial 26, [71, 75, 59, 82, 64, 0, 30], ⟨367, true, (30331/250000)⟩⟩, ⟨.polynomial 27, [13, 74, 70, 97, 14, 9, 36], ⟨258, true, (151421/1000000)⟩⟩, ⟨.polynomial 28, [72, 75, 64, 10, 71, 76, 37], ⟨578, true, (24277/250000)⟩⟩, ⟨.polynomial 29, [62, 87, 79, 75, 82, 18, 32], ⟨356, true, (23433/200000)⟩⟩, ⟨.polynomial 30, [17, 62, 90, 75, 95, 63, 31], ⟨256, true, (146177/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (146177/1000000)⟩, ⟨356, true, (23433/200000)⟩, ⟨578, true, (24277/250000)⟩, ⟨258, true, (151421/1000000)⟩, ⟨367, true, (30331/250000)⟩, ⟨357, true, (65477/500000)⟩, ⟨136, true, (161947/500000)⟩, ⟨147, true, (62113/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [31, 64, 98, 16, 113, 3, 35], ⟨26, true, (49147/250000)⟩⟩, ⟨.polynomial 32, [23, 15, 97, 85, 102, 75, 41], ⟨258, true, (19051/100000)⟩⟩, ⟨.polynomial 33, [100, 4, 72, 0, 99, 66, 37], ⟨267, true, (136681/1000000)⟩⟩, ⟨.polynomial 34, [100, 64, 95, 23, 99, 65, 33], ⟨479, true, (18589/125000)⟩⟩, ⟨.polynomial 35, [80, 86, 5, 15, 92, 69, 46], ⟨169, true, (25769/250000)⟩⟩, ⟨.polynomial 36, [16, 2, 17, 75, 101, 67, 51], ⟨679, true, (101563/1000000)⟩⟩, ⟨.polynomial 37, [96, 68, 83, 10, 91, 76, 47], ⟨567, true, (6473/62500)⟩⟩, ⟨.polynomial 38, [125, 71, 122, 88, 124, 76, 49], ⟨68, true, (116201/500000)⟩⟩]
def state4 : List Endpoint := [⟨68, true, (116201/500000)⟩, ⟨567, true, (6473/62500)⟩, ⟨679, true, (101563/1000000)⟩, ⟨169, true, (25769/250000)⟩, ⟨479, true, (18589/125000)⟩, ⟨267, true, (136681/1000000)⟩, ⟨258, true, (19051/100000)⟩, ⟨26, true, (49147/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨68, true, (116201/500000)⟩, ⟨567, true, (6473/62500)⟩, ⟨679, true, (101563/1000000)⟩, ⟨169, true, (25769/250000)⟩, ⟨479, true, (18589/125000)⟩, ⟨267, true, (136681/1000000)⟩, ⟨26, true, (49147/250000)⟩, ⟨256, true, (146177/1000000)⟩, ⟨356, true, (23433/200000)⟩, ⟨367, true, (30331/250000)⟩, ⟨357, true, (65477/500000)⟩, ⟨136, true, (161947/500000)⟩, ⟨147, true, (62113/500000)⟩, ⟨689, true, (135141/1000000)⟩, ⟨36, true, (117423/500000)⟩, ⟨237, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (8167/50000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨234, true, (54261/500000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨29, true, (51957/500000)⟩, ⟨37, true, (124947/1000000)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26189858473/31500500000)⟩, ⟨29, false, (33492287/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 29, 30, 31, 33, 35, 40, 41, 42, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 77, 78, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 100, 102, 103, 104, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 128, 129, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [21, 13, 75, 64, 78, 55, 30], ⟨268, true, (1019/8000)⟩⟩, ⟨.polynomial 40, [58, 0, 74, 56, 76, 53, 38], ⟨689, true, (156137/1000000)⟩⟩, ⟨.polynomial 41, [63, 66, 69, 57, 73, 54, 34], ⟨168, true, (67817/250000)⟩⟩, ⟨.polynomial 42, [62, 67, 13, 58, 72, 55, 35], ⟨678, true, (100803/1000000)⟩⟩, ⟨.polynomial 43, [75, 2, 24, 23, 72, 7, 31], ⟨369, true, (176271/1000000)⟩⟩, ⟨.polynomial 44, [11, 93, 81], ⟨24, true, (95647/250000)⟩⟩, ⟨.polynomial 45, [20, 94, 76], ⟨34, true, (210423/500000)⟩⟩, ⟨.polynomial 46, [94, 90, 19], ⟨14, true, (155113/500000)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (155113/500000)⟩, ⟨34, true, (210423/500000)⟩, ⟨24, true, (95647/250000)⟩, ⟨369, true, (176271/1000000)⟩, ⟨678, true, (100803/1000000)⟩, ⟨168, true, (67817/250000)⟩, ⟨689, true, (156137/1000000)⟩, ⟨268, true, (1019/8000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [96, 8, 63], ⟨48, true, (209201/500000)⟩⟩, ⟨.polynomial 48, [96, 89, 13], ⟨49, true, (41839/125000)⟩⟩, ⟨.polynomial 49, [96, 91, 11], ⟨56, true, (9049/31250)⟩⟩, ⟨.polynomial 50, [26, 83, 74], ⟨239, true, (288863/1000000)⟩⟩, ⟨.polynomial 51, [88, 19, 72], ⟨245, true, (332177/1000000)⟩⟩, ⟨.polynomial 52, [89, 18, 69], ⟨247, true, (322681/1000000)⟩⟩, ⟨.polynomial 53, [90, 49, 33], ⟨269, false, (10193/15625)⟩⟩, ⟨.polynomial 54, [37, 20, 66], ⟨126, true, (8323/25000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (8323/25000)⟩, ⟨269, false, (10193/15625)⟩, ⟨247, true, (322681/1000000)⟩, ⟨245, true, (332177/1000000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨56, true, (9049/31250)⟩, ⟨49, true, (41839/125000)⟩, ⟨48, true, (209201/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [86, 24, 76], ⟨345, true, (60633/200000)⟩⟩, ⟨.polynomial 56, [87, 26, 73], ⟨347, true, (76831/250000)⟩⟩, ⟨.polynomial 57, [88, 13, 37], ⟨349, true, (200207/500000)⟩⟩, ⟨.polynomial 58, [75, 74, 15], ⟨478, true, (286803/1000000)⟩⟩, ⟨.polynomial 59, [14, 61], ⟨28, true, (5049/50000)⟩⟩, ⟨.polynomial 60, [12, 70], ⟨248, true, (27239/200000)⟩⟩, ⟨.polynomial 61, [10, 51], ⟨123, true, (11383/100000)⟩⟩, ⟨.polynomial 62, [15, 66], ⟨15, true, (11147/100000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (11147/100000)⟩, ⟨123, true, (11383/100000)⟩, ⟨248, true, (27239/200000)⟩, ⟨28, true, (5049/50000)⟩, ⟨478, true, (286803/1000000)⟩, ⟨349, true, (200207/500000)⟩, ⟨347, true, (76831/250000)⟩, ⟨345, true, (60633/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [11, 52], ⟨258, true, (20699/100000)⟩⟩, ⟨.polynomial 64, [11, 51], ⟨278, true, (136591/1000000)⟩⟩, ⟨.polynomial 65, [14, 11], ⟨236, true, (104659/1000000)⟩⟩, ⟨.polynomial 66, [9, 59], ⟨357, true, (6717/40000)⟩⟩, ⟨.polynomial 67, [8, 56], ⟨578, true, (44679/250000)⟩⟩, ⟨.polynomial 68, [5], ⟨13, true, (11147/100000)⟩⟩, ⟨.polynomial 69, [101], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 70, [14], ⟨135, false, (139367/200000)⟩⟩]
def state8 : List Endpoint := [⟨135, false, (139367/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (11147/100000)⟩, ⟨578, true, (44679/250000)⟩, ⟨357, true, (6717/40000)⟩, ⟨236, true, (104659/1000000)⟩, ⟨278, true, (136591/1000000)⟩, ⟨258, true, (20699/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 72, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [83, 110, 122, 40, 0, 76], ⟨16, false, (58357/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [84, 111, 123, 41, 82, 75], ⟨69, false, (674951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [85, 112, 124, 42, 3, 75], ⟨236, false, (515641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,1, false⟩, [86, 113, 125, 43, 129, 73], ⟨126, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [87, 114, 126, 44, 61, 73], ⟨269, false, (78277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [88, 115, 127, 45, 9, 16, 70], ⟨136, false, (9529/15625)⟩⟩]
def state9 : List Endpoint := [⟨136, false, (9529/15625)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨69, false, (674951/1000000)⟩, ⟨16, false, (58357/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [89, 116, 128, 46, 32, 117], ⟨146, true, (16919/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [90, 117, 129, 47, 31, 116], ⟨469, true, (34663/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [91, 118, 130, 48, 127, 115, 99], ⟨569, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [89, 113, 131, 57, 19, 110, 104], ⟨156, true, (81177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 16, 130, 68, 126, 109, 97], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [89, 108, 125, 69, 134, 28, 102], ⟨457, true, (5523/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [90, 109, 126, 70, 35, 54, 3], ⟨567, true, (136919/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [90, 1, 133, 134, 96, 84], ⟨247, false, (293593/500000)⟩⟩]
def state10 : List Endpoint := [⟨247, false, (293593/500000)⟩, ⟨567, true, (136919/1000000)⟩, ⟨457, true, (5523/40000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (81177/500000)⟩, ⟨569, true, (118069/1000000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨247, false, (293593/500000)⟩, ⟨567, true, (136919/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨156, true, (81177/500000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (9529/15625)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨69, false, (674951/1000000)⟩, ⟨16, false, (58357/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (139367/200000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (44679/250000)⟩, ⟨357, true, (6717/40000)⟩, ⟨236, true, (104659/1000000)⟩, ⟨278, true, (136591/1000000)⟩, ⟨258, true, (20699/100000)⟩, ⟨15, true, (11147/100000)⟩, ⟨123, true, (11383/100000)⟩, ⟨248, true, (27239/200000)⟩, ⟨28, true, (5049/50000)⟩, ⟨349, true, (200207/500000)⟩, ⟨347, true, (76831/250000)⟩, ⟨345, true, (60633/200000)⟩, ⟨126, true, (8323/25000)⟩, ⟨247, true, (322681/1000000)⟩, ⟨245, true, (332177/1000000)⟩, ⟨239, true, (288863/1000000)⟩, ⟨49, true, (41839/125000)⟩, ⟨34, true, (210423/500000)⟩, ⟨24, true, (95647/250000)⟩, ⟨168, true, (67817/250000)⟩, ⟨679, true, (101563/1000000)⟩, ⟨267, true, (136681/1000000)⟩, ⟨256, true, (146177/1000000)⟩, ⟨356, true, (23433/200000)⟩, ⟨136, true, (161947/500000)⟩, ⟨147, true, (62113/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (8167/50000)⟩, ⟨138, true, (112739/1000000)⟩, ⟨127, true, (103239/1000000)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (5270219271/6300100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 41, 42, 45, 50, 53, 55, 56, 59, 60, 64, 65, 66, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 134, 135, 136, 138, 139, 140, 141, 142] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [11, 69, 95, 97, 32, 42, 4], ⟨479, true, (76193/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 2,3, false⟩, [11, 37, 95, 96, 107, 19, 32], ⟨237, true, (121593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [62, 82, 89, 0, 32, 29, 77], ⟨457, true, (148497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [62, 80, 41, 94, 69, 66], ⟨56, false, (29219/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 9, 32, 95, 97, 88, 49], ⟨368, true, (47547/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 46, 51, 34, 98, 89, 50], ⟨378, true, (50133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [64, 47, 52, 35, 94, 81, 77], ⟨579, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [7, 81, 44, 98, 95, 82, 0], ⟨569, true, (63317/500000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (63317/500000)⟩, ⟨579, true, (119361/1000000)⟩, ⟨378, true, (50133/500000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (29219/50000)⟩, ⟨457, true, (148497/1000000)⟩, ⟨237, true, (121593/1000000)⟩, ⟨479, true, (76193/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [65, 7, 95, 37, 100, 51], ⟨127, true, (5471/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [65, 81, 0, 98, 27, 48, 49], ⟨367, true, (130667/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,1, false⟩, [18, 79, 47, 1, 102, 15], ⟨147, true, (6321/50000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [19, 80, 48, 2, 101, 53, 15], ⟨479, true, (636/3125)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [20, 81, 49, 3, 100, 83, 4], ⟨579, true, (126421/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [20, 49, 100, 50, 117, 111, 109], ⟨17, true, (120623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [67, 3, 96, 40, 67], ⟨347, false, (26283/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [68, 4, 97, 41, 69, 30], ⟨457, false, (17969/50000)⟩⟩]
def state12 : List Endpoint := [⟨457, false, (17969/50000)⟩, ⟨347, false, (26283/40000)⟩, ⟨17, true, (120623/1000000)⟩, ⟨579, true, (126421/1000000)⟩, ⟨479, true, (636/3125)⟩, ⟨147, true, (6321/50000)⟩, ⟨367, true, (130667/1000000)⟩, ⟨127, true, (5471/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [1, 90, 6, 101, 97, 58, 18], ⟨169, true, (13631/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [31, 89, 99, 34, 12, 87, 52], ⟨678, true, (68119/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [24, 87, 8, 100, 104, 23], ⟨147, true, (15809/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [25, 88, 9, 101, 102, 22], ⟨157, true, (26623/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [70, 90, 93, 97, 54, 125, 44], ⟨26, true, (52963/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [71, 91, 94, 98, 54, 124, 123], ⟨36, true, (278941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [72, 92, 95, 99, 51, 111, 41], ⟨267, true, (158919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [73, 93, 96, 100, 77, 107], ⟨346, false, (108861/500000)⟩⟩]
def state13 : List Endpoint := [⟨346, false, (108861/500000)⟩, ⟨267, true, (158919/1000000)⟩, ⟨36, true, (278941/1000000)⟩, ⟨26, true, (52963/250000)⟩, ⟨157, true, (26623/250000)⟩, ⟨147, true, (15809/125000)⟩, ⟨678, true, (68119/500000)⟩, ⟨169, true, (13631/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, false, (108861/500000)⟩, ⟨267, true, (158919/1000000)⟩, ⟨36, true, (278941/1000000)⟩, ⟨26, true, (52963/250000)⟩, ⟨157, true, (26623/250000)⟩, ⟨147, true, (15809/125000)⟩, ⟨678, true, (68119/500000)⟩, ⟨169, true, (13631/100000)⟩, ⟨457, false, (17969/50000)⟩, ⟨17, true, (120623/1000000)⟩, ⟨579, true, (126421/1000000)⟩, ⟨479, true, (636/3125)⟩, ⟨569, true, (63317/500000)⟩, ⟨378, true, (50133/500000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (29219/50000)⟩, ⟨457, true, (148497/1000000)⟩, ⟨237, true, (121593/1000000)⟩, ⟨567, true, (136919/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨469, true, (34663/250000)⟩, ⟨146, true, (16919/125000)⟩, ⟨136, false, (9529/15625)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (139367/200000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (44679/250000)⟩, ⟨357, true, (6717/40000)⟩, ⟨278, true, (136591/1000000)⟩, ⟨258, true, (20699/100000)⟩, ⟨15, true, (11147/100000)⟩, ⟨123, true, (11383/100000)⟩, ⟨248, true, (27239/200000)⟩, ⟨349, true, (200207/500000)⟩, ⟨347, true, (76831/250000)⟩, ⟨345, true, (60633/200000)⟩, ⟨245, true, (332177/1000000)⟩, ⟨168, true, (67817/250000)⟩, ⟨356, true, (23433/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨359, true, (8167/50000)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 16, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 54, 59, 63, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [48, 67, 69, 73, 38, 31, 13], ⟨367, true, (83267/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [49, 68, 70, 74, 38, 45, 76], ⟨369, true, (92061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [50, 69, 71, 75, 13, 12, 67], ⟨679, true, (127721/1000000)⟩⟩, ⟨.polynomial 73, [73, 0], ⟨249, true, (727571/1000000)⟩⟩, ⟨.polynomial 0, [7, 96, 88], ⟨24, true, (99463/250000)⟩⟩, ⟨.polynomial 74, [7, 97, 85], ⟨34, true, (464941/1000000)⟩⟩, ⟨.polynomial 75, [97, 96, 22], ⟨45, true, (334497/1000000)⟩⟩, ⟨.polynomial 76, [98, 16, 12], ⟨14, true, (68019/200000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (68019/200000)⟩, ⟨45, true, (334497/1000000)⟩, ⟨34, true, (464941/1000000)⟩, ⟨24, true, (99463/250000)⟩, ⟨249, true, (727571/1000000)⟩, ⟨679, true, (127721/1000000)⟩, ⟨369, true, (92061/500000)⟩, ⟨367, true, (83267/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [99, 95, 19], ⟨49, true, (4869/12500)⟩⟩, ⟨.polynomial 78, [99, 97, 27], ⟨56, true, (322919/1000000)⟩⟩, ⟨.polynomial 79, [19, 98, 76], ⟨16, true, (306623/1000000)⟩⟩, ⟨.polynomial 80, [28, 93, 87], ⟨239, true, (307593/1000000)⟩⟩, ⟨.polynomial 81, [96, 13, 82], ⟨247, true, (344919/1000000)⟩⟩, ⟨.polynomial 3, [67, 95, 24], ⟨247, false, (23199/40000)⟩⟩, ⟨.polynomial 3, [68, 1, 96], ⟨479, false, (27411/62500)⟩⟩, ⟨.polynomial 82, [98, 97, 25], ⟨259, true, (312421/1000000)⟩⟩]
def state15 : List Endpoint := [⟨259, true, (312421/1000000)⟩, ⟨479, false, (27411/62500)⟩, ⟨247, false, (23199/40000)⟩, ⟨247, true, (344919/1000000)⟩, ⟨239, true, (307593/1000000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨56, true, (322919/1000000)⟩, ⟨49, true, (4869/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [48, 98, 81], ⟨289, true, (322591/1000000)⟩⟩, ⟨.polynomial 84, [97, 16, 87], ⟨347, true, (176267/500000)⟩⟩, ⟨.polynomial 85, [98, 16, 38], ⟨349, true, (207887/500000)⟩⟩, ⟨.polynomial 86, [96, 95, 38], ⟨139, true, (59747/200000)⟩⟩, ⟨.polynomial 87, [41, 89, 61], ⟨148, true, (24981/50000)⟩⟩, ⟨.polynomial 88, [91, 90, 27], ⟨478, true, (161119/500000)⟩⟩, ⟨.polynomial 4, [16, 112, 116, 113, 82], ⟨37, true, (5681/40000)⟩⟩, ⟨.polynomial 6, [18, 66, 118, 19, 78], ⟨29, true, (60659/500000)⟩⟩]
def state16 : List Endpoint := [⟨29, true, (60659/500000)⟩, ⟨37, true, (5681/40000)⟩, ⟨478, true, (161119/500000)⟩, ⟨148, true, (24981/50000)⟩, ⟨139, true, (59747/200000)⟩, ⟨349, true, (207887/500000)⟩, ⟨347, true, (176267/500000)⟩, ⟨289, true, (322591/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [110, 20, 12, 60, 77], ⟨234, true, (62497/500000)⟩⟩, ⟨.polynomial 8, [110, 107, 12, 68, 79], ⟨127, true, (55943/500000)⟩⟩, ⟨.polynomial 9, [61, 105, 112, 107, 84], ⟨138, true, (14229/125000)⟩⟩, ⟨.polynomial 90, [113, 8, 15, 106, 85], ⟨389, true, (10193/100000)⟩⟩, ⟨.polynomial 91, [106, 42, 70, 1, 50], ⟨358, true, (105443/1000000)⟩⟩, ⟨.polynomial 10, [21, 113, 121, 114, 93], ⟨146, true, (69689/500000)⟩⟩, ⟨.polynomial 11, [122, 26, 21, 114, 94], ⟨469, true, (37641/250000)⟩⟩, ⟨.polynomial 92, [6, 1, 115, 112, 86], ⟨346, true, (11689/125000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (11689/125000)⟩, ⟨469, true, (37641/250000)⟩, ⟨146, true, (69689/500000)⟩, ⟨358, true, (105443/1000000)⟩, ⟨389, true, (10193/100000)⟩, ⟨138, true, (14229/125000)⟩, ⟨127, true, (55943/500000)⟩, ⟨234, true, (62497/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 93, [7, 11, 117, 111, 83], ⟨248, true, (28977/200000)⟩⟩, ⟨.polynomial 14, [127, 105, 26, 4, 85], ⟨58, true, (398277/1000000)⟩⟩, ⟨.polynomial 94, [27, 102, 68, 105, 63], ⟨59, true, (67769/500000)⟩⟩, ⟨.polynomial 95, [113, 107, 6, 109, 87], ⟨158, true, (87583/250000)⟩⟩, ⟨.polynomial 17, [75, 104, 114, 107, 65], ⟨359, true, (127517/500000)⟩⟩, ⟨.polynomial 96, [109, 105, 108, 1, 66], ⟨589, true, (191267/1000000)⟩⟩, ⟨.polynomial 97, [123, 104, 12, 8, 62], ⟨147, true, (127669/1000000)⟩⟩, ⟨.polynomial 19, [120, 107, 19, 113, 67], ⟨149, true, (4549/31250)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (4549/31250)⟩, ⟨147, true, (127669/1000000)⟩, ⟨589, true, (191267/1000000)⟩, ⟨359, true, (127517/500000)⟩, ⟨158, true, (87583/250000)⟩, ⟨59, true, (67769/500000)⟩, ⟨58, true, (398277/1000000)⟩, ⟨248, true, (28977/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨149, true, (4549/31250)⟩, ⟨147, true, (127669/1000000)⟩, ⟨589, true, (191267/1000000)⟩, ⟨359, true, (127517/500000)⟩, ⟨59, true, (67769/500000)⟩, ⟨58, true, (398277/1000000)⟩, ⟨248, true, (28977/200000)⟩, ⟨346, true, (11689/125000)⟩, ⟨469, true, (37641/250000)⟩, ⟨146, true, (69689/500000)⟩, ⟨358, true, (105443/1000000)⟩, ⟨389, true, (10193/100000)⟩, ⟨138, true, (14229/125000)⟩, ⟨234, true, (62497/500000)⟩, ⟨29, true, (60659/500000)⟩, ⟨37, true, (5681/40000)⟩, ⟨478, true, (161119/500000)⟩, ⟨139, true, (59747/200000)⟩, ⟨347, true, (176267/500000)⟩, ⟨289, true, (322591/1000000)⟩, ⟨259, true, (312421/1000000)⟩, ⟨479, false, (27411/62500)⟩, ⟨247, false, (23199/40000)⟩, ⟨247, true, (344919/1000000)⟩, ⟨239, true, (307593/1000000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨56, true, (322919/1000000)⟩, ⟨45, true, (334497/1000000)⟩, ⟨34, true, (464941/1000000)⟩, ⟨24, true, (99463/250000)⟩, ⟨249, true, (727571/1000000)⟩, ⟨679, true, (127721/1000000)⟩, ⟨367, true, (83267/500000)⟩, ⟨346, false, (108861/500000)⟩, ⟨36, true, (278941/1000000)⟩, ⟨157, true, (26623/250000)⟩, ⟨169, true, (13631/100000)⟩, ⟨457, false, (17969/50000)⟩, ⟨17, true, (120623/1000000)⟩, ⟨579, true, (126421/1000000)⟩, ⟨479, true, (636/3125)⟩, ⟨569, true, (63317/500000)⟩, ⟨368, true, (47547/500000)⟩, ⟨56, false, (29219/50000)⟩, ⟨457, true, (148497/1000000)⟩, ⟨179, true, (22547/200000)⟩, ⟨269, false, (78277/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (44679/250000)⟩, ⟨258, true, (20699/100000)⟩, ⟨345, true, (60633/200000)⟩, ⟨245, true, (332177/1000000)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2600526981/3150050000)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 42, 44, 47, 48, 49, 50, 51, 52, 54, 55, 56, 59, 63, 64, 65, 66, 67, 69, 70, 73, 79, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 98, [98, 52, 97, 16, 37], ⟨78, true, (32409/250000)⟩⟩, ⟨.polynomial 20, [24, 86, 91, 19, 22], ⟨237, true, (73947/500000)⟩⟩, ⟨.polynomial 99, [25, 47, 92, 3, 23], ⟨127, true, (28933/250000)⟩⟩, ⟨.polynomial 100, [17, 3, 99, 33, 72], ⟨129, true, (51677/500000)⟩⟩, ⟨.polynomial 101, [82, 102, 4, 101, 85, 42, 55], ⟨79, true, (21833/200000)⟩⟩, ⟨.polynomial 22, [82, 35, 7, 97, 46, 11, 72], ⟨689, true, (158371/1000000)⟩⟩, ⟨.polynomial 23, [15, 96, 82, 36, 86, 2, 52], ⟨147, true, (1441/10000)⟩⟩, ⟨.polynomial 25, [62, 92, 88, 5, 27, 25, 72], ⟨357, true, (44149/250000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (44149/250000)⟩, ⟨147, true, (1441/10000)⟩, ⟨689, true, (158371/1000000)⟩, ⟨79, true, (21833/200000)⟩, ⟨129, true, (51677/500000)⟩, ⟨127, true, (28933/250000)⟩, ⟨237, true, (73947/500000)⟩, ⟨78, true, (32409/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [85, 97, 50, 92, 18, 17, 66], ⟨356, true, (120829/1000000)⟩⟩, ⟨.polynomial 30, [15, 50, 28, 92, 39, 86, 65], ⟨256, true, (33331/200000)⟩⟩, ⟨.polynomial 31, [39, 87, 102, 15, 109, 63, 69], ⟨26, true, (9679/40000)⟩⟩, ⟨.polynomial 32, [24, 13, 41, 21, 35, 93, 72], ⟨258, true, (2823/12500)⟩⟩, ⟨.polynomial 33, [104, 64, 92, 0, 35, 89, 71], ⟨267, true, (18079/100000)⟩⟩, ⟨.polynomial 38, [41, 90, 40, 55, 114, 92, 76], ⟨68, true, (269157/1000000)⟩⟩, ⟨.polynomial 39, [27, 8, 44, 56, 38, 93, 75], ⟨268, true, (142437/1000000)⟩⟩, ⟨.polynomial 40, [96, 0, 35, 94, 45, 92, 82], ⟨689, true, (8389/50000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (8389/50000)⟩, ⟨268, true, (142437/1000000)⟩, ⟨68, true, (269157/1000000)⟩, ⟨267, true, (18079/100000)⟩, ⟨258, true, (2823/12500)⟩, ⟨26, true, (9679/40000)⟩, ⟨256, true, (33331/200000)⟩, ⟨356, true, (120829/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [100, 58, 103, 95, 105, 93, 79], ⟨168, true, (135913/500000)⟩⟩, ⟨.polynomial 42, [61, 59, 9, 96, 35, 94, 80], ⟨678, true, (136481/1000000)⟩⟩, ⟨.polynomial 43, [107, 2, 30, 26, 106, 54, 76], ⟨369, true, (194233/1000000)⟩⟩, ⟨.polynomial 102, [32, 58, 73, 109, 74, 104, 40], ⟨235, true, (85377/500000)⟩⟩, ⟨.polynomial 103, [49, 69, 86], ⟨14, false, (727643/1000000)⟩⟩, ⟨.polynomial 44, [10, 120, 113], ⟨24, true, (17119/40000)⟩⟩, ⟨.polynomial 45, [56, 121, 29], ⟨34, true, (465453/1000000)⟩⟩, ⟨.polynomial 46, [121, 61, 16], ⟨14, true, (357723/1000000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (357723/1000000)⟩, ⟨34, true, (465453/1000000)⟩, ⟨24, true, (17119/40000)⟩, ⟨14, false, (727643/1000000)⟩, ⟨235, true, (85377/500000)⟩, ⟨369, true, (194233/1000000)⟩, ⟨678, true, (136481/1000000)⟩, ⟨168, true, (135913/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨14, true, (357723/1000000)⟩, ⟨34, true, (465453/1000000)⟩, ⟨24, true, (17119/40000)⟩, ⟨14, false, (727643/1000000)⟩, ⟨235, true, (85377/500000)⟩, ⟨369, true, (194233/1000000)⟩, ⟨678, true, (136481/1000000)⟩, ⟨168, true, (135913/500000)⟩, ⟨689, true, (8389/50000)⟩, ⟨268, true, (142437/1000000)⟩, ⟨68, true, (269157/1000000)⟩, ⟨267, true, (18079/100000)⟩, ⟨258, true, (2823/12500)⟩, ⟨26, true, (9679/40000)⟩, ⟨256, true, (33331/200000)⟩, ⟨356, true, (120829/1000000)⟩, ⟨147, true, (1441/10000)⟩, ⟨79, true, (21833/200000)⟩, ⟨129, true, (51677/500000)⟩, ⟨127, true, (28933/250000)⟩, ⟨237, true, (73947/500000)⟩, ⟨78, true, (32409/250000)⟩, ⟨149, true, (4549/31250)⟩, ⟨359, true, (127517/500000)⟩, ⟨59, true, (67769/500000)⟩, ⟨346, true, (11689/125000)⟩, ⟨469, true, (37641/250000)⟩, ⟨389, true, (10193/100000)⟩, ⟨138, true, (14229/125000)⟩, ⟨234, true, (62497/500000)⟩, ⟨29, true, (60659/500000)⟩, ⟨37, true, (5681/40000)⟩, ⟨139, true, (59747/200000)⟩, ⟨259, true, (312421/1000000)⟩, ⟨247, false, (23199/40000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨56, true, (322919/1000000)⟩, ⟨249, true, (727571/1000000)⟩, ⟨679, true, (127721/1000000)⟩, ⟨367, true, (83267/500000)⟩, ⟨346, false, (108861/500000)⟩, ⟨157, true, (26623/250000)⟩, ⟨479, true, (636/3125)⟩, ⟨56, false, (29219/50000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨236, false, (515641/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨478, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 27, 28, 31, 32, 35, 36, 37, 38, 39, 41, 44, 46, 49, 50, 54, 55, 56, 57, 59, 64, 67, 71, 72, 73, 74, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [90, 10, 71], ⟨48, true, (455157/1000000)⟩⟩, ⟨.polynomial 48, [90, 18, 43], ⟨49, true, (81137/200000)⟩⟩, ⟨.polynomial 104, [47, 85, 42], ⟨234, false, (640363/1000000)⟩⟩, ⟨.polynomial 50, [23, 84, 79], ⟨239, true, (166947/500000)⟩⟩, ⟨.polynomial 51, [87, 18, 79], ⟨245, true, (70531/200000)⟩⟩, ⟨.polynomial 52, [88, 16, 77], ⟨247, true, (36679/100000)⟩⟩, ⟨.polynomial 105, [0, 64, 87], ⟨479, false, (83341/200000)⟩⟩, ⟨.polynomial 54, [26, 18, 75], ⟨126, true, (194761/500000)⟩⟩]
def state22 : List Endpoint := [⟨126, true, (194761/500000)⟩, ⟨479, false, (83341/200000)⟩, ⟨247, true, (36679/100000)⟩, ⟨245, true, (70531/200000)⟩, ⟨239, true, (166947/500000)⟩, ⟨234, false, (640363/1000000)⟩, ⟨49, true, (81137/200000)⟩, ⟨48, true, (455157/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [33, 23, 83], ⟨345, true, (307341/1000000)⟩⟩, ⟨.polynomial 56, [34, 48, 81], ⟨347, true, (176523/500000)⟩⟩, ⟨.polynomial 57, [35, 15, 36], ⟨349, true, (438309/1000000)⟩⟩, ⟨.polynomial 58, [83, 82, 17], ⟨478, true, (322481/1000000)⟩⟩, ⟨.polynomial 60, [11, 78], ⟨248, true, (148159/1000000)⟩⟩, ⟨.polynomial 61, [9, 66], ⟨123, true, (5263/40000)⟩⟩, ⟨.polynomial 106, [49, 57], ⟨15, true, (131467/1000000)⟩⟩, ⟨.polynomial 64, [9, 65], ⟨278, true, (77631/500000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (77631/500000)⟩, ⟨15, true, (131467/1000000)⟩, ⟨123, true, (5263/40000)⟩, ⟨248, true, (148159/1000000)⟩, ⟨478, true, (322481/1000000)⟩, ⟨349, true, (438309/1000000)⟩, ⟨347, true, (176523/500000)⟩, ⟨345, true, (307341/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [6, 72], ⟨357, true, (48227/250000)⟩⟩, ⟨.polynomial 67, [5, 69], ⟨578, true, (50237/250000)⟩⟩, ⟨.polynomial 68, [3], ⟨13, true, (131467/1000000)⟩⟩, ⟨.polynomial 70, [10], ⟨135, false, (692659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [86, 103, 110, 33, 67, 17], ⟨236, false, (100261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [87, 104, 111, 34, 51, 79], ⟨269, false, (623871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,5, false⟩, [88, 105, 112, 35, 114, 26, 78], ⟨356, false, (243681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [89, 106, 113, 36, 4, 9, 78], ⟨136, false, (604769/1000000)⟩⟩]
def state24 : List Endpoint := [⟨136, false, (604769/1000000)⟩, ⟨356, false, (243681/1000000)⟩, ⟨269, false, (623871/1000000)⟩, ⟨236, false, (100261/200000)⟩, ⟨135, false, (692659/1000000)⟩, ⟨13, true, (131467/1000000)⟩, ⟨578, true, (50237/250000)⟩, ⟨357, true, (48227/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [90, 107, 114, 37, 24, 108], ⟨146, true, (141753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [91, 108, 115, 38, 23, 62], ⟨469, true, (152743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [92, 109, 116, 39, 50, 59, 99], ⟨569, true, (128307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 10, 115, 58, 114, 59, 97], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [91, 104, 45, 59, 64, 43, 1], ⟨567, true, (72561/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [90, 105, 110, 49, 24, 20, 102], ⟨457, true, (75771/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [90, 105, 44, 113, 95, 92], ⟨56, false, (583299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [90, 6, 23, 114, 60, 111], ⟨346, true, (93851/1000000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (93851/1000000)⟩, ⟨56, false, (583299/1000000)⟩, ⟨457, true, (75771/500000)⟩, ⟨567, true, (72561/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨569, true, (128307/1000000)⟩, ⟨469, true, (152743/1000000)⟩, ⟨146, true, (141753/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 7, 24, 115, 117, 111, 60], ⟨368, true, (9521/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [92, 49, 52, 27, 118, 112, 61], ⟨378, true, (101717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [93, 50, 53, 28, 67, 107, 104], ⟨579, true, (129073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [69, 107, 46, 118, 31, 89, 111], ⟨369, false, (492341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [70, 108, 47, 119, 69, 109, 1], ⟨569, true, (8373/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [95, 79, 118, 31, 66, 33], ⟨237, true, (38247/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, true⟩, [96, 80, 119, 32, 122, 56], ⟨127, true, (116887/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [83, 107, 50, 0, 76, 61, 13], ⟨479, true, (46627/200000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (46627/200000)⟩, ⟨127, true, (116887/1000000)⟩, ⟨237, true, (38247/250000)⟩, ⟨569, true, (8373/62500)⟩, ⟨369, false, (492341/1000000)⟩, ⟨579, true, (129073/1000000)⟩, ⟨378, true, (101717/1000000)⟩, ⟨368, true, (9521/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨479, true, (46627/200000)⟩, ⟨127, true, (116887/1000000)⟩, ⟨237, true, (38247/250000)⟩, ⟨569, true, (8373/62500)⟩, ⟨369, false, (492341/1000000)⟩, ⟨378, true, (101717/1000000)⟩, ⟨368, true, (9521/100000)⟩, ⟨346, true, (93851/1000000)⟩, ⟨56, false, (583299/1000000)⟩, ⟨457, true, (75771/500000)⟩, ⟨567, true, (72561/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨469, true, (152743/1000000)⟩, ⟨146, true, (141753/1000000)⟩, ⟨136, false, (604769/1000000)⟩, ⟨356, false, (243681/1000000)⟩, ⟨269, false, (623871/1000000)⟩, ⟨236, false, (100261/200000)⟩, ⟨135, false, (692659/1000000)⟩, ⟨578, true, (50237/250000)⟩, ⟨357, true, (48227/250000)⟩, ⟨278, true, (77631/500000)⟩, ⟨123, true, (5263/40000)⟩, ⟨248, true, (148159/1000000)⟩, ⟨349, true, (438309/1000000)⟩, ⟨347, true, (176523/500000)⟩, ⟨479, false, (83341/200000)⟩, ⟨247, true, (36679/100000)⟩, ⟨245, true, (70531/200000)⟩, ⟨239, true, (166947/500000)⟩, ⟨234, false, (640363/1000000)⟩, ⟨34, true, (465453/1000000)⟩, ⟨24, true, (17119/40000)⟩, ⟨14, false, (727643/1000000)⟩, ⟨168, true, (135913/500000)⟩, ⟨689, true, (8389/50000)⟩, ⟨268, true, (142437/1000000)⟩, ⟨267, true, (18079/100000)⟩, ⟨258, true, (2823/12500)⟩, ⟨356, true, (120829/1000000)⟩, ⟨147, true, (1441/10000)⟩, ⟨78, true, (32409/250000)⟩, ⟨149, true, (4549/31250)⟩, ⟨359, true, (127517/500000)⟩, ⟨389, true, (10193/100000)⟩, ⟨259, true, (312421/1000000)⟩, ⟨16, true, (306623/1000000)⟩, ⟨249, true, (727571/1000000)⟩, ⟨679, true, (127721/1000000)⟩, ⟨346, false, (108861/500000)⟩, ⟨157, true, (26623/250000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 33, 34, 35, 36, 37, 41, 42, 43, 47, 48, 49, 51, 52, 55, 56, 61, 62, 63, 67, 73, 75, 77, 78, 80, 81, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [51, 71, 37, 1, 45, 73, 3], ⟨579, true, (133139/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [17, 49, 85, 38, 97, 47, 91], ⟨17, true, (31211/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [63, 80, 41, 9, 31, 49, 47], ⟨269, true, (106207/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [64, 81, 42, 10, 82, 3, 2], ⟨679, true, (17201/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [64, 44, 84, 29, 65, 58], ⟨457, false, (10973/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [23, 55, 85, 25, 11, 77, 39], ⟨678, true, (143143/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [63, 78, 80, 84, 37, 101, 100], ⟨36, true, (289701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [64, 79, 81, 85, 32, 27, 12], ⟨367, true, (9217/50000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (9217/50000)⟩, ⟨36, true, (289701/1000000)⟩, ⟨678, true, (143143/1000000)⟩, ⟨457, false, (10973/31250)⟩, ⟨679, true, (17201/125000)⟩, ⟨269, true, (106207/250000)⟩, ⟨17, true, (31211/250000)⟩, ⟨579, true, (133139/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [65, 80, 82, 86, 32, 51, 52], ⟨369, true, (55001/250000)⟩⟩, ⟨.polynomial 73, [84, 5], ⟨249, true, (368729/500000)⟩⟩, ⟨.polynomial 75, [102, 101, 19], ⟨45, true, (168771/500000)⟩⟩, ⟨.polynomial 76, [103, 9, 51], ⟨14, true, (45243/125000)⟩⟩, ⟨.polynomial 78, [103, 101, 22], ⟨56, true, (165561/500000)⟩⟩, ⟨.polynomial 107, [104, 54, 32], ⟨58, true, (13237/31250)⟩⟩, ⟨.polynomial 79, [12, 103, 85], ⟨16, true, (77711/250000)⟩⟩, ⟨.polynomial 80, [17, 99, 94], ⟨239, true, (84747/250000)⟩⟩]
def state28 : List Endpoint := [⟨239, true, (84747/250000)⟩, ⟨16, true, (77711/250000)⟩, ⟨58, true, (13237/31250)⟩, ⟨56, true, (165561/500000)⟩, ⟨14, true, (45243/125000)⟩, ⟨45, true, (168771/500000)⟩, ⟨249, true, (368729/500000)⟩, ⟨369, true, (55001/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [79, 100, 16], ⟨247, false, (13759/25000)⟩⟩, ⟨.polynomial 82, [102, 101, 16], ⟨259, true, (319139/1000000)⟩⟩, ⟨.polynomial 83, [39, 102, 88], ⟨289, true, (170631/500000)⟩⟩, ⟨.polynomial 108, [26, 58, 97], ⟨345, true, (1923/6250)⟩⟩, ⟨.polynomial 84, [27, 12, 95], ⟨347, true, (371191/1000000)⟩⟩, ⟨.polynomial 85, [28, 12, 33], ⟨349, true, (233299/500000)⟩⟩, ⟨.polynomial 86, [102, 101, 33], ⟨139, true, (300829/1000000)⟩⟩, ⟨.polynomial 87, [36, 97, 57], ⟨148, true, (506579/1000000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (506579/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨349, true, (233299/500000)⟩, ⟨347, true, (371191/1000000)⟩, ⟨345, true, (1923/6250)⟩, ⟨289, true, (170631/500000)⟩, ⟨259, true, (319139/1000000)⟩, ⟨247, false, (13759/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 88, [99, 98, 18], ⟨478, true, (329143/1000000)⟩⟩, ⟨.polynomial 89, [113, 15, 9, 48, 87], ⟨234, true, (33887/250000)⟩⟩, ⟨.polynomial 9, [48, 108, 114, 109, 56], ⟨138, true, (59949/500000)⟩⟩, ⟨.polynomial 90, [115, 5, 11, 109, 57], ⟨389, true, (23399/200000)⟩⟩, ⟨.polynomial 91, [109, 34, 67, 1, 42], ⟨358, true, (21667/200000)⟩⟩, ⟨.polynomial 109, [18, 115, 122, 57, 98], ⟨456, true, (46513/500000)⟩⟩, ⟨.polynomial 10, [18, 116, 123, 117, 99], ⟨146, true, (71161/500000)⟩⟩, ⟨.polynomial 92, [5, 0, 117, 114, 95], ⟨346, true, (47823/500000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (47823/500000)⟩, ⟨146, true, (71161/500000)⟩, ⟨456, true, (46513/500000)⟩, ⟨358, true, (21667/200000)⟩, ⟨389, true, (23399/200000)⟩, ⟨138, true, (59949/500000)⟩, ⟨234, true, (33887/250000)⟩, ⟨478, true, (329143/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨346, true, (47823/500000)⟩, ⟨146, true, (71161/500000)⟩, ⟨456, true, (46513/500000)⟩, ⟨358, true, (21667/200000)⟩, ⟨389, true, (23399/200000)⟩, ⟨138, true, (59949/500000)⟩, ⟨234, true, (33887/250000)⟩, ⟨478, true, (329143/1000000)⟩, ⟨148, true, (506579/1000000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨347, true, (371191/1000000)⟩, ⟨345, true, (1923/6250)⟩, ⟨289, true, (170631/500000)⟩, ⟨259, true, (319139/1000000)⟩, ⟨247, false, (13759/25000)⟩, ⟨239, true, (84747/250000)⟩, ⟨16, true, (77711/250000)⟩, ⟨58, true, (13237/31250)⟩, ⟨56, true, (165561/500000)⟩, ⟨14, true, (45243/125000)⟩, ⟨45, true, (168771/500000)⟩, ⟨249, true, (368729/500000)⟩, ⟨369, true, (55001/250000)⟩, ⟨367, true, (9217/50000)⟩, ⟨36, true, (289701/1000000)⟩, ⟨457, false, (10973/31250)⟩, ⟨679, true, (17201/125000)⟩, ⟨269, true, (106207/250000)⟩, ⟨17, true, (31211/250000)⟩, ⟨579, true, (133139/1000000)⟩, ⟨479, true, (46627/200000)⟩, ⟨569, true, (8373/62500)⟩, ⟨369, false, (492341/1000000)⟩, ⟨368, true, (9521/100000)⟩, ⟨56, false, (583299/1000000)⟩, ⟨567, true, (72561/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨356, false, (243681/1000000)⟩, ⟨269, false, (623871/1000000)⟩, ⟨236, false, (100261/200000)⟩, ⟨135, false, (692659/1000000)⟩, ⟨578, true, (50237/250000)⟩, ⟨479, false, (83341/200000)⟩, ⟨247, true, (36679/100000)⟩, ⟨245, true, (70531/200000)⟩, ⟨24, true, (17119/40000)⟩, ⟨14, false, (727643/1000000)⟩, ⟨689, true, (8389/50000)⟩, ⟨268, true, (142437/1000000)⟩, ⟨258, true, (2823/12500)⟩, ⟨147, true, (1441/10000)⟩, ⟨149, true, (4549/31250)⟩, ⟨346, false, (108861/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 38, 40, 42, 43, 47, 48, 49, 50, 51, 58, 59, 60, 64, 65, 67, 68, 70, 72, 74, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 110, [86, 30, 21, 76, 14], ⟨469, true, (164011/1000000)⟩⟩, ⟨.polynomial 111, [12, 52, 84, 78, 62], ⟨145, true, (132433/1000000)⟩⟩, ⟨.polynomial 95, [83, 80, 5, 0, 65], ⟨158, true, (176593/500000)⟩⟩, ⟨.polynomial 17, [14, 77, 84, 80, 59], ⟨359, true, (128203/500000)⟩⟩, ⟨.polynomial 96, [82, 78, 81, 1, 60], ⟨589, true, (96067/500000)⟩⟩, ⟨.polynomial 18, [101, 56, 95, 92, 51], ⟨129, true, (21461/200000)⟩⟩, ⟨.polynomial 19, [89, 80, 15, 4, 46], ⟨149, true, (150697/1000000)⟩⟩, ⟨.polynomial 98, [99, 48, 98, 14, 32], ⟨78, true, (140397/1000000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (140397/1000000)⟩, ⟨149, true, (150697/1000000)⟩, ⟨129, true, (21461/200000)⟩, ⟨589, true, (96067/500000)⟩, ⟨359, true, (128203/500000)⟩, ⟨158, true, (176593/500000)⟩, ⟨145, true, (132433/1000000)⟩, ⟨469, true, (164011/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 20, [51, 87, 92, 18, 50], ⟨237, true, (82351/500000)⟩⟩, ⟨.polynomial 99, [52, 45, 93, 59, 51], ⟨127, true, (66617/500000)⟩⟩, ⟨.polynomial 112, [18, 1, 15, 53, 92, 0, 72], ⟨278, true, (79751/500000)⟩⟩, ⟨.polynomial 23, [12, 95, 83, 32, 87, 5, 49], ⟨147, true, (18393/125000)⟩⟩, ⟨.polynomial 113, [47, 94, 53, 12, 85, 22, 75], ⟨678, true, (144901/1000000)⟩⟩, ⟨.polynomial 114, [58, 93, 32, 4, 109, 23, 79], ⟨37, true, (19101/125000)⟩⟩, ⟨.polynomial 29, [87, 97, 47, 12, 17, 15, 72], ⟨356, true, (15367/125000)⟩⟩, ⟨.polynomial 115, [88, 36, 63, 92, 64, 14, 72], ⟨256, true, (4269/25000)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (4269/25000)⟩, ⟨356, true, (15367/125000)⟩, ⟨37, true, (19101/125000)⟩, ⟨678, true, (144901/1000000)⟩, ⟨147, true, (18393/125000)⟩, ⟨278, true, (79751/500000)⟩, ⟨127, true, (66617/500000)⟩, ⟨237, true, (82351/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 116, [22, 89, 98, 0, 104, 18, 53], ⟨248, true, (38101/250000)⟩⟩, ⟨.polynomial 30, [0, 48, 29, 19, 38, 90, 74], ⟨256, true, (10841/62500)⟩⟩, ⟨.polynomial 31, [63, 91, 104, 35, 111, 67, 77], ⟨26, true, (259893/1000000)⟩⟩, ⟨.polynomial 32, [25, 14, 40, 22, 34, 97, 80], ⟨258, true, (60721/250000)⟩⟩, ⟨.polynomial 33, [106, 61, 96, 0, 63, 93, 79], ⟨267, true, (9777/50000)⟩⟩, ⟨.polynomial 117, [65, 57, 98, 11, 34, 9, 86], ⟨157, true, (56957/500000)⟩⟩, ⟨.polynomial 39, [28, 69, 43, 55, 37, 97, 83], ⟨268, true, (30157/200000)⟩⟩, ⟨.polynomial 40, [100, 0, 36, 98, 44, 96, 90], ⟨689, true, (4283/25000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (4283/25000)⟩, ⟨268, true, (30157/200000)⟩, ⟨157, true, (56957/500000)⟩, ⟨267, true, (9777/50000)⟩, ⟨258, true, (60721/250000)⟩, ⟨26, true, (259893/1000000)⟩, ⟨256, true, (10841/62500)⟩, ⟨248, true, (38101/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [22, 57, 105, 99, 107, 97, 87], ⟨168, true, (34211/125000)⟩⟩, ⟨.polynomial 118, [31, 1, 107, 52, 113, 24, 57], ⟨248, true, (79197/500000)⟩⟩, ⟨.polynomial 119, [71, 62, 45, 110, 122, 56, 92], ⟨79, true, (119209/1000000)⟩⟩, ⟨.polynomial 102, [33, 56, 38, 111, 71, 106, 69], ⟨235, true, (190681/1000000)⟩⟩, ⟨.polynomial 120, [36, 107, 33, 58, 110, 64, 90], ⟨789, true, (3913/40000)⟩⟩, ⟨.polynomial 103, [74, 83, 95], ⟨14, false, (8719/12500)⟩⟩, ⟨.polynomial 44, [11, 123, 116], ⟨24, true, (445893/1000000)⟩⟩, ⟨.polynomial 45, [55, 124, 31], ⟨34, true, (478347/1000000)⟩⟩]
def state34 : List Endpoint := [⟨34, true, (478347/1000000)⟩, ⟨24, true, (445893/1000000)⟩, ⟨14, false, (8719/12500)⟩, ⟨789, true, (3913/40000)⟩, ⟨235, true, (190681/1000000)⟩, ⟨79, true, (119209/1000000)⟩, ⟨248, true, (79197/500000)⟩, ⟨168, true, (34211/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨34, true, (478347/1000000)⟩, ⟨24, true, (445893/1000000)⟩, ⟨14, false, (8719/12500)⟩, ⟨789, true, (3913/40000)⟩, ⟨235, true, (190681/1000000)⟩, ⟨79, true, (119209/1000000)⟩, ⟨248, true, (79197/500000)⟩, ⟨168, true, (34211/125000)⟩, ⟨689, true, (4283/25000)⟩, ⟨268, true, (30157/200000)⟩, ⟨157, true, (56957/500000)⟩, ⟨267, true, (9777/50000)⟩, ⟨258, true, (60721/250000)⟩, ⟨26, true, (259893/1000000)⟩, ⟨256, true, (10841/62500)⟩, ⟨356, true, (15367/125000)⟩, ⟨37, true, (19101/125000)⟩, ⟨678, true, (144901/1000000)⟩, ⟨147, true, (18393/125000)⟩, ⟨278, true, (79751/500000)⟩, ⟨127, true, (66617/500000)⟩, ⟨237, true, (82351/500000)⟩, ⟨78, true, (140397/1000000)⟩, ⟨149, true, (150697/1000000)⟩, ⟨359, true, (128203/500000)⟩, ⟨145, true, (132433/1000000)⟩, ⟨469, true, (164011/1000000)⟩, ⟨346, true, (47823/500000)⟩, ⟨456, true, (46513/500000)⟩, ⟨389, true, (23399/200000)⟩, ⟨138, true, (59949/500000)⟩, ⟨234, true, (33887/250000)⟩, ⟨139, true, (300829/1000000)⟩, ⟨259, true, (319139/1000000)⟩, ⟨247, false, (13759/25000)⟩, ⟨16, true, (77711/250000)⟩, ⟨56, true, (165561/500000)⟩, ⟨45, true, (168771/500000)⟩, ⟨249, true, (368729/500000)⟩, ⟨369, true, (55001/250000)⟩, ⟨367, true, (9217/50000)⟩, ⟨679, true, (17201/125000)⟩, ⟨17, true, (31211/250000)⟩, ⟨579, true, (133139/1000000)⟩, ⟨479, true, (46627/200000)⟩, ⟨569, true, (8373/62500)⟩, ⟨56, false, (583299/1000000)⟩, ⟨236, false, (100261/200000)⟩, ⟨346, false, (108861/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 34, 36, 37, 38, 41, 45, 46, 48, 50, 52, 53, 54, 55, 58, 60, 61, 62, 63, 66, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [86, 42, 18], ⟨14, true, (91247/250000)⟩⟩, ⟨.polynomial 104, [48, 81, 49], ⟨234, false, (626027/1000000)⟩⟩, ⟨.polynomial 50, [23, 80, 75], ⟨239, true, (175351/500000)⟩⟩, ⟨.polynomial 51, [83, 17, 31], ⟨245, true, (179741/500000)⟩⟩, ⟨.polynomial 52, [84, 15, 75], ⟨247, true, (19077/50000)⟩⟩, ⟨.polynomial 53, [85, 65, 31], ⟨269, false, (154871/250000)⟩⟩, ⟨.polynomial 105, [1, 66, 84], ⟨479, false, (80391/200000)⟩⟩, ⟨.polynomial 54, [27, 18, 74], ⟨126, true, (210887/500000)⟩⟩]
def state35 : List Endpoint := [⟨126, true, (210887/500000)⟩, ⟨479, false, (80391/200000)⟩, ⟨269, false, (154871/250000)⟩, ⟨247, true, (19077/50000)⟩, ⟨245, true, (179741/500000)⟩, ⟨239, true, (175351/500000)⟩, ⟨234, false, (626027/1000000)⟩, ⟨14, true, (91247/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 121, [27, 86, 11], ⟨289, true, (350327/1000000)⟩⟩, ⟨.polynomial 55, [36, 24, 37], ⟨345, true, (38951/125000)⟩⟩, ⟨.polynomial 56, [37, 50, 81], ⟨347, true, (186493/500000)⟩⟩, ⟨.polynomial 57, [38, 50, 37], ⟨349, true, (479661/1000000)⟩⟩, ⟨.polynomial 58, [83, 82, 29], ⟨478, true, (330901/1000000)⟩⟩, ⟨.polynomial 122, [83, 39, 21], ⟨489, true, (428331/1000000)⟩⟩, ⟨.polynomial 61, [11, 70], ⟨123, true, (69099/500000)⟩⟩, ⟨.polynomial 106, [50, 61], ⟨15, true, (26721/200000)⟩⟩]
def state36 : List Endpoint := [⟨15, true, (26721/200000)⟩, ⟨123, true, (69099/500000)⟩, ⟨489, true, (428331/1000000)⟩, ⟨478, true, (330901/1000000)⟩, ⟨349, true, (479661/1000000)⟩, ⟨347, true, (186493/500000)⟩, ⟨345, true, (38951/125000)⟩, ⟨289, true, (350327/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 66, [5, 74], ⟨357, true, (50951/250000)⟩⟩, ⟨.polynomial 67, [4, 72], ⟨578, true, (41239/200000)⟩⟩, ⟨.polynomial 68, [2], ⟨13, true, (26721/200000)⟩⟩, ⟨.polynomial 69, [44], ⟨134, false, (867567/1000000)⟩⟩, ⟨.polynomial 70, [10], ⟨135, false, (86049/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [87, 101, 108, 34, 72, 19], ⟨236, false, (490833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [88, 102, 109, 35, 3, 7, 2], ⟨136, false, (597067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [89, 103, 110, 36, 60, 19], ⟨456, true, (46973/500000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (46973/500000)⟩, ⟨136, false, (597067/1000000)⟩, ⟨236, false, (490833/1000000)⟩, ⟨135, false, (86049/125000)⟩, ⟨134, false, (867567/1000000)⟩, ⟨13, true, (26721/200000)⟩, ⟨578, true, (41239/200000)⟩, ⟨357, true, (50951/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,1, false⟩, [90, 104, 111, 37, 23, 105], ⟨146, true, (142733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 8, 110, 41, 109, 57, 94], ⟨179, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [90, 99, 31, 42, 62, 41, 71], ⟨567, true, (74343/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [90, 100, 105, 48, 23, 17, 99], ⟨457, true, (9557/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [89, 3, 20, 108, 59, 105], ⟨346, true, (95709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [90, 4, 21, 109, 111, 105, 59], ⟨368, true, (47927/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [91, 48, 50, 25, 112, 106, 60], ⟨378, true, (26177/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [65, 102, 42, 111, 35, 89, 14], ⟨356, false, (12027/50000)⟩⟩]
def state38 : List Endpoint := [⟨356, false, (12027/50000)⟩, ⟨378, true, (26177/250000)⟩, ⟨368, true, (47927/500000)⟩, ⟨346, true, (95709/1000000)⟩, ⟨457, true, (9557/62500)⟩, ⟨567, true, (74343/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨146, true, (142733/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [66, 103, 43, 112, 29, 89, 105], ⟨369, false, (471571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [67, 104, 44, 113, 66, 105, 76], ⟨569, true, (27599/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [68, 105, 45, 114, 112, 27], ⟨679, false, (50079/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,3, false⟩, [95, 79, 113, 30, 66, 32], ⟨237, true, (167043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [96, 80, 114, 31, 42, 27], ⟨278, true, (21163/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [86, 104, 48, 57, 75, 60, 63], ⟨479, true, (240459/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [87, 105, 49, 58, 71, 107, 4], ⟨579, true, (17007/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [33, 80, 117, 50, 129, 74, 123], ⟨17, true, (125703/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (125703/1000000)⟩, ⟨579, true, (17007/125000)⟩, ⟨479, true, (240459/1000000)⟩, ⟨278, true, (21163/125000)⟩, ⟨237, true, (167043/1000000)⟩, ⟨679, false, (50079/200000)⟩, ⟨569, true, (27599/200000)⟩, ⟨369, false, (471571/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨17, true, (125703/1000000)⟩, ⟨579, true, (17007/125000)⟩, ⟨479, true, (240459/1000000)⟩, ⟨278, true, (21163/125000)⟩, ⟨237, true, (167043/1000000)⟩, ⟨679, false, (50079/200000)⟩, ⟨569, true, (27599/200000)⟩, ⟨369, false, (471571/1000000)⟩, ⟨356, false, (12027/50000)⟩, ⟨378, true, (26177/250000)⟩, ⟨368, true, (47927/500000)⟩, ⟨346, true, (95709/1000000)⟩, ⟨457, true, (9557/62500)⟩, ⟨567, true, (74343/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨146, true, (142733/1000000)⟩, ⟨456, true, (46973/500000)⟩, ⟨136, false, (597067/1000000)⟩, ⟨236, false, (490833/1000000)⟩, ⟨135, false, (86049/125000)⟩, ⟨134, false, (867567/1000000)⟩, ⟨578, true, (41239/200000)⟩, ⟨357, true, (50951/250000)⟩, ⟨15, true, (26721/200000)⟩, ⟨123, true, (69099/500000)⟩, ⟨489, true, (428331/1000000)⟩, ⟨349, true, (479661/1000000)⟩, ⟨347, true, (186493/500000)⟩, ⟨479, false, (80391/200000)⟩, ⟨269, false, (154871/250000)⟩, ⟨247, true, (19077/50000)⟩, ⟨239, true, (175351/500000)⟩, ⟨234, false, (626027/1000000)⟩, ⟨34, true, (478347/1000000)⟩, ⟨24, true, (445893/1000000)⟩, ⟨14, false, (8719/12500)⟩, ⟨789, true, (3913/40000)⟩, ⟨248, true, (79197/500000)⟩, ⟨168, true, (34211/125000)⟩, ⟨689, true, (4283/25000)⟩, ⟨268, true, (30157/200000)⟩, ⟨157, true, (56957/500000)⟩, ⟨258, true, (60721/250000)⟩, ⟨256, true, (10841/62500)⟩, ⟨356, true, (15367/125000)⟩, ⟨147, true, (18393/125000)⟩, ⟨78, true, (140397/1000000)⟩, ⟨149, true, (150697/1000000)⟩, ⟨359, true, (128203/500000)⟩, ⟨469, true, (164011/1000000)⟩, ⟨389, true, (23399/200000)⟩, ⟨259, true, (319139/1000000)⟩, ⟨249, true, (368729/500000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 33, 34, 35, 37, 38, 40, 41, 42, 43, 46, 47, 48, 49, 50, 52, 54, 55, 58, 62, 63, 64, 66, 69, 73, 78, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [62, 16, 44, 11, 31, 52, 51], ⟨269, true, (436357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [21, 46, 78, 28, 63, 57], ⟨457, false, (346343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 6,8, true⟩, [21, 43, 79, 24, 12, 73, 40], ⟨678, true, (73483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [62, 74, 76, 19, 36, 95, 94], ⟨36, true, (292811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [63, 75, 77, 20, 66, 83], ⟨346, false, (43271/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [64, 76, 78, 21, 32, 27, 14], ⟨367, true, (193327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [65, 77, 79, 22, 32, 54, 56], ⟨369, true, (238107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [66, 78, 80, 23, 9, 8, 43], ⟨679, true, (141453/1000000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (141453/1000000)⟩, ⟨369, true, (238107/1000000)⟩, ⟨367, true, (193327/1000000)⟩, ⟨346, false, (43271/200000)⟩, ⟨36, true, (292811/1000000)⟩, ⟨678, true, (73483/500000)⟩, ⟨457, false, (346343/1000000)⟩, ⟨269, true, (436357/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 73, [82, 0], ⟨249, true, (741303/1000000)⟩⟩, ⟨.polynomial 75, [98, 97, 21], ⟨45, true, (10591/31250)⟩⟩, ⟨.polynomial 76, [99, 10, 55], ⟨14, true, (365847/1000000)⟩⟩, ⟨.polynomial 78, [99, 97, 24], ⟨56, true, (167343/500000)⟩⟩, ⟨.polynomial 107, [100, 58, 33], ⟨58, true, (54949/125000)⟩⟩, ⟨.polynomial 79, [13, 99, 83], ⟨16, true, (311703/1000000)⟩⟩, ⟨.polynomial 80, [18, 95, 90], ⟨239, true, (353043/1000000)⟩⟩, ⟨.polynomial 123, [98, 58, 31], ⟨245, true, (180201/500000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (180201/500000)⟩, ⟨239, true, (353043/1000000)⟩, ⟨16, true, (311703/1000000)⟩, ⟨58, true, (54949/125000)⟩, ⟨56, true, (167343/500000)⟩, ⟨14, true, (365847/1000000)⟩, ⟨45, true, (10591/31250)⟩, ⟨249, true, (741303/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [80, 97, 18], ⟨247, false, (135759/250000)⟩⟩, ⟨.polynomial 82, [99, 98, 18], ⟨259, true, (40257/125000)⟩⟩, ⟨.polynomial 83, [21, 99, 54], ⟨289, true, (360129/1000000)⟩⟩, ⟨.polynomial 108, [30, 63, 35], ⟨345, true, (312591/1000000)⟩⟩, ⟨.polynomial 84, [31, 14, 94], ⟨347, true, (95509/250000)⟩⟩, ⟨.polynomial 85, [32, 14, 70], ⟨349, true, (497827/1000000)⟩⟩, ⟨.polynomial 86, [99, 98, 36], ⟨139, true, (301051/1000000)⟩⟩, ⟨.polynomial 124, [39, 96, 94], ⟨458, true, (139973/500000)⟩⟩]
def state42 : List Endpoint := [⟨458, true, (139973/500000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨349, true, (497827/1000000)⟩, ⟨347, true, (95509/250000)⟩, ⟨345, true, (312591/1000000)⟩, ⟨289, true, (360129/1000000)⟩, ⟨259, true, (40257/125000)⟩, ⟨247, false, (135759/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [39, 97, 62], ⟨148, true, (509421/1000000)⟩⟩, ⟨.polynomial 88, [99, 98, 22], ⟨478, true, (166483/500000)⟩⟩, ⟨.polynomial 89, [111, 17, 11, 63, 89], ⟨234, true, (28491/200000)⟩⟩, ⟨.polynomial 125, [57, 8, 64, 108, 91], ⟨278, true, (173571/1000000)⟩⟩, ⟨.polynomial 9, [52, 107, 113, 108, 60], ⟨138, true, (123627/1000000)⟩⟩, ⟨.polynomial 90, [114, 7, 14, 108, 61], ⟨389, true, (126401/1000000)⟩⟩, ⟨.polynomial 91, [108, 40, 74, 1, 47], ⟨358, true, (111501/1000000)⟩⟩, ⟨.polynomial 109, [21, 114, 121, 15, 100], ⟨456, true, (18851/200000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (18851/200000)⟩, ⟨358, true, (111501/1000000)⟩, ⟨389, true, (126401/1000000)⟩, ⟨138, true, (123627/1000000)⟩, ⟨278, true, (173571/1000000)⟩, ⟨234, true, (28491/200000)⟩, ⟨478, true, (166483/500000)⟩, ⟨148, true, (509421/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 10, [21, 115, 122, 116, 101], ⟨146, true, (2232/15625)⟩⟩, ⟨.polynomial 92, [6, 0, 116, 113, 98], ⟨346, true, (96853/1000000)⟩⟩, ⟨.polynomial 126, [18, 81, 118, 109, 98], ⟨145, true, (135601/1000000)⟩⟩, ⟨.polynomial 127, [119, 109, 118, 80, 18], ⟨146, true, (144053/1000000)⟩⟩, ⟨.polynomial 110, [119, 38, 27, 110, 19], ⟨469, true, (33627/200000)⟩⟩, ⟨.polynomial 94, [27, 109, 60, 112, 93], ⟨59, true, (17951/125000)⟩⟩, ⟨.polynomial 17, [18, 110, 116, 113, 94], ⟨359, true, (257899/1000000)⟩⟩, ⟨.polynomial 18, [132, 86, 126, 123, 74], ⟨129, true, (112623/1000000)⟩⟩]
def state44 : List Endpoint := [⟨129, true, (112623/1000000)⟩, ⟨359, true, (257899/1000000)⟩, ⟨59, true, (17951/125000)⟩, ⟨469, true, (33627/200000)⟩, ⟨146, true, (144053/1000000)⟩, ⟨145, true, (135601/1000000)⟩, ⟨346, true, (96853/1000000)⟩, ⟨146, true, (2232/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨129, true, (112623/1000000)⟩, ⟨359, true, (257899/1000000)⟩, ⟨59, true, (17951/125000)⟩, ⟨469, true, (33627/200000)⟩, ⟨146, true, (144053/1000000)⟩, ⟨145, true, (135601/1000000)⟩, ⟨346, true, (96853/1000000)⟩, ⟨456, true, (18851/200000)⟩, ⟨358, true, (111501/1000000)⟩, ⟨389, true, (126401/1000000)⟩, ⟨138, true, (123627/1000000)⟩, ⟨278, true, (173571/1000000)⟩, ⟨234, true, (28491/200000)⟩, ⟨478, true, (166483/500000)⟩, ⟨148, true, (509421/1000000)⟩, ⟨458, true, (139973/500000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨347, true, (95509/250000)⟩, ⟨345, true, (312591/1000000)⟩, ⟨289, true, (360129/1000000)⟩, ⟨259, true, (40257/125000)⟩, ⟨247, false, (135759/250000)⟩, ⟨245, true, (180201/500000)⟩, ⟨239, true, (353043/1000000)⟩, ⟨16, true, (311703/1000000)⟩, ⟨58, true, (54949/125000)⟩, ⟨56, true, (167343/500000)⟩, ⟨14, true, (365847/1000000)⟩, ⟨45, true, (10591/31250)⟩, ⟨249, true, (741303/1000000)⟩, ⟨679, true, (141453/1000000)⟩, ⟨369, true, (238107/1000000)⟩, ⟨367, true, (193327/1000000)⟩, ⟨346, false, (43271/200000)⟩, ⟨36, true, (292811/1000000)⟩, ⟨457, false, (346343/1000000)⟩, ⟨269, true, (436357/1000000)⟩, ⟨579, true, (17007/125000)⟩, ⟨479, true, (240459/1000000)⟩, ⟨679, false, (50079/200000)⟩, ⟨569, true, (27599/200000)⟩, ⟨369, false, (471571/1000000)⟩, ⟨356, false, (12027/50000)⟩, ⟨368, true, (47927/500000)⟩, ⟨567, true, (74343/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨236, false, (490833/1000000)⟩, ⟨135, false, (86049/125000)⟩, ⟨134, false, (867567/1000000)⟩, ⟨578, true, (41239/200000)⟩, ⟨489, true, (428331/1000000)⟩, ⟨479, false, (80391/200000)⟩, ⟨269, false, (154871/250000)⟩, ⟨247, true, (19077/50000)⟩, ⟨24, true, (445893/1000000)⟩, ⟨689, true, (4283/25000)⟩, ⟨268, true, (30157/200000)⟩, ⟨258, true, (60721/250000)⟩, ⟨147, true, (18393/125000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (411273663349/627500000000)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 45, 46, 47, 48, 50, 53, 54, 58, 59, 60, 61, 65, 68, 69, 70, 74, 79, 80, 82, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 19, [86, 78, 16, 5, 47], ⟨149, true, (153059/1000000)⟩⟩, ⟨.polynomial 98, [96, 50, 95, 14, 36], ⟨78, true, (5791/40000)⟩⟩, ⟨.polynomial 20, [55, 84, 89, 19, 53], ⟨237, true, (176667/1000000)⟩⟩, ⟨.polynomial 99, [56, 48, 90, 61, 54], ⟨127, true, (35813/250000)⟩⟩, ⟨.polynomial 128, [24, 54, 23, 85, 74], ⟨589, true, (39119/200000)⟩⟩, ⟨.polynomial 23, [9, 92, 81, 34, 85, 5, 57], ⟨147, true, (149821/1000000)⟩⟩, ⟨.polynomial 113, [50, 91, 55, 12, 83, 23, 74], ⟨678, true, (74703/500000)⟩⟩, ⟨.polynomial 114, [61, 90, 34, 4, 106, 24, 78], ⟨37, true, (161587/1000000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (161587/1000000)⟩, ⟨678, true, (74703/500000)⟩, ⟨147, true, (149821/1000000)⟩, ⟨589, true, (39119/200000)⟩, ⟨127, true, (35813/250000)⟩, ⟨237, true, (176667/1000000)⟩, ⟨78, true, (5791/40000)⟩, ⟨149, true, (153059/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [85, 94, 51, 13, 16, 12, 72], ⟨356, true, (124307/1000000)⟩⟩, ⟨.polynomial 115, [86, 38, 65, 90, 66, 12, 72], ⟨256, true, (44461/250000)⟩⟩, ⟨.polynomial 116, [22, 87, 95, 0, 101, 17, 52], ⟨248, true, (160279/1000000)⟩⟩, ⟨.polynomial 30, [0, 51, 30, 18, 40, 88, 74], ⟨256, true, (179569/1000000)⟩⟩, ⟨.polynomial 31, [66, 89, 101, 37, 108, 69, 77], ⟨26, true, (68047/250000)⟩⟩, ⟨.polynomial 32, [25, 8, 42, 21, 36, 28, 80], ⟨258, true, (253591/1000000)⟩⟩, ⟨.polynomial 33, [103, 63, 94, 0, 67, 91, 79], ⟨267, true, (202947/1000000)⟩⟩, ⟨.polynomial 129, [93, 107, 108, 59, 17, 91, 54], ⟨15, true, (143103/1000000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (143103/1000000)⟩, ⟨267, true, (202947/1000000)⟩, ⟨258, true, (253591/1000000)⟩, ⟨26, true, (68047/250000)⟩, ⟨256, true, (179569/1000000)⟩, ⟨248, true, (160279/1000000)⟩, ⟨256, true, (44461/250000)⟩, ⟨356, true, (124307/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 39, [28, 71, 45, 59, 39, 95, 83], ⟨268, true, (31081/200000)⟩⟩, ⟨.polynomial 40, [98, 0, 37, 96, 46, 94, 89], ⟨689, true, (34587/200000)⟩⟩, ⟨.polynomial 41, [23, 61, 102, 97, 104, 95, 86], ⟨168, true, (274527/1000000)⟩⟩, ⟨.polynomial 118, [31, 1, 104, 55, 110, 22, 60], ⟨248, true, (34291/200000)⟩⟩, ⟨.polynomial 119, [74, 65, 47, 107, 119, 58, 91], ⟨79, true, (6143/50000)⟩⟩, ⟨.polynomial 102, [33, 58, 39, 108, 43, 103, 72], ⟨235, true, (25491/125000)⟩⟩, ⟨.polynomial 120, [36, 104, 32, 60, 107, 67, 70], ⟨789, true, (50603/500000)⟩⟩, ⟨.polynomial 103, [77, 83, 94], ⟨14, false, (339801/500000)⟩⟩]
def state47 : List Endpoint := [⟨14, false, (339801/500000)⟩, ⟨789, true, (50603/500000)⟩, ⟨235, true, (25491/125000)⟩, ⟨79, true, (6143/50000)⟩, ⟨248, true, (34291/200000)⟩, ⟨168, true, (274527/1000000)⟩, ⟨689, true, (34587/200000)⟩, ⟨268, true, (31081/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨14, false, (339801/500000)⟩, ⟨789, true, (50603/500000)⟩, ⟨235, true, (25491/125000)⟩, ⟨79, true, (6143/50000)⟩, ⟨248, true, (34291/200000)⟩, ⟨168, true, (274527/1000000)⟩, ⟨689, true, (34587/200000)⟩, ⟨15, true, (143103/1000000)⟩, ⟨267, true, (202947/1000000)⟩, ⟨258, true, (253591/1000000)⟩, ⟨26, true, (68047/250000)⟩, ⟨256, true, (179569/1000000)⟩, ⟨356, true, (124307/1000000)⟩, ⟨37, true, (161587/1000000)⟩, ⟨678, true, (74703/500000)⟩, ⟨147, true, (149821/1000000)⟩, ⟨127, true, (35813/250000)⟩, ⟨237, true, (176667/1000000)⟩, ⟨78, true, (5791/40000)⟩, ⟨149, true, (153059/1000000)⟩, ⟨359, true, (257899/1000000)⟩, ⟨469, true, (33627/200000)⟩, ⟨146, true, (144053/1000000)⟩, ⟨145, true, (135601/1000000)⟩, ⟨346, true, (96853/1000000)⟩, ⟨456, true, (18851/200000)⟩, ⟨389, true, (126401/1000000)⟩, ⟨278, true, (173571/1000000)⟩, ⟨234, true, (28491/200000)⟩, ⟨139, true, (301051/1000000)⟩, ⟨259, true, (40257/125000)⟩, ⟨247, false, (135759/250000)⟩, ⟨16, true, (311703/1000000)⟩, ⟨56, true, (167343/500000)⟩, ⟨45, true, (10591/31250)⟩, ⟨249, true, (741303/1000000)⟩, ⟨679, true, (141453/1000000)⟩, ⟨369, true, (238107/1000000)⟩, ⟨367, true, (193327/1000000)⟩, ⟨346, false, (43271/200000)⟩, ⟨36, true, (292811/1000000)⟩, ⟨579, true, (17007/125000)⟩, ⟨479, true, (240459/1000000)⟩, ⟨569, true, (27599/200000)⟩, ⟨236, false, (490833/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨139, false, (1944855587423/3137500000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 33, 35, 36, 40, 44, 45, 48, 50, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [10, 81, 74], ⟨24, true, (114547/250000)⟩⟩, ⟨.polynomial 45, [41, 82, 25], ⟨34, true, (60333/125000)⟩⟩, ⟨.polynomial 104, [46, 76, 41], ⟨234, false, (153547/250000)⟩⟩, ⟨.polynomial 50, [20, 75, 70], ⟨239, true, (362667/1000000)⟩⟩, ⟨.polynomial 51, [78, 15, 29], ⟨245, true, (45853/125000)⟩⟩, ⟨.polynomial 52, [79, 13, 70], ⟨247, true, (388947/1000000)⟩⟩, ⟨.polynomial 53, [80, 62, 27], ⟨269, false, (1923/3125)⟩⟩, ⟨.polynomial 105, [1, 63, 79], ⟨479, false, (98637/250000)⟩⟩]
def state48 : List Endpoint := [⟨479, false, (98637/250000)⟩, ⟨269, false, (1923/3125)⟩, ⟨247, true, (388947/1000000)⟩, ⟨245, true, (45853/125000)⟩, ⟨239, true, (362667/1000000)⟩, ⟨234, false, (153547/250000)⟩, ⟨34, true, (60333/125000)⟩, ⟨24, true, (114547/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [24, 16, 69], ⟨126, true, (439199/1000000)⟩⟩, ⟨.polynomial 130, [17, 81, 45], ⟨269, true, (2187/5000)⟩⟩, ⟨.polynomial 121, [37, 82, 11], ⟨289, true, (367777/1000000)⟩⟩, ⟨.polynomial 55, [35, 23, 36], ⟨345, true, (63083/200000)⟩⟩, ⟨.polynomial 56, [36, 50, 77], ⟨347, true, (19159/50000)⟩⟩, ⟨.polynomial 57, [37, 50, 34], ⟨349, true, (100619/200000)⟩⟩, ⟨.polynomial 58, [79, 78, 28], ⟨478, true, (167703/500000)⟩⟩, ⟨.polynomial 122, [79, 36, 21], ⟨489, true, (43407/100000)⟩⟩]
def state49 : List Endpoint := [⟨489, true, (43407/100000)⟩, ⟨478, true, (167703/500000)⟩, ⟨349, true, (100619/200000)⟩, ⟨347, true, (19159/50000)⟩, ⟨345, true, (63083/200000)⟩, ⟨289, true, (367777/1000000)⟩, ⟨269, true, (2187/5000)⟩, ⟨126, true, (439199/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [12, 68], ⟨123, true, (142913/1000000)⟩⟩, ⟨.polynomial 66, [4, 71], ⟨357, true, (104687/500000)⟩⟩, ⟨.polynomial 67, [3, 69], ⟨578, true, (104501/500000)⟩⟩, ⟨.polynomial 68, [26], ⟨13, true, (143103/1000000)⟩⟩, ⟨.polynomial 69, [43], ⟨134, false, (864399/1000000)⟩⟩, ⟨.polynomial 70, [9], ⟨135, false, (136917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [82, 96, 103, 32, 69, 19], ⟨236, false, (241093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [83, 97, 104, 33, 3, 6, 2], ⟨136, false, (296419/500000)⟩⟩]
def state50 : List Endpoint := [⟨136, false, (296419/500000)⟩, ⟨236, false, (241093/500000)⟩, ⟨135, false, (136917/200000)⟩, ⟨134, false, (864399/1000000)⟩, ⟨13, true, (143103/1000000)⟩, ⟨578, true, (104501/500000)⟩, ⟨357, true, (104687/500000)⟩, ⟨123, true, (142913/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [84, 98, 105, 34, 58, 19], ⟨456, true, (1189/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 7, 104, 38, 103, 54, 88], ⟨179, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [84, 93, 29, 39, 59, 38, 69], ⟨567, true, (3019/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [84, 49, 18, 101, 55, 98], ⟨346, true, (97049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [59, 93, 36, 102, 30, 82, 10], ⟨356, false, (234303/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [60, 94, 37, 103, 25, 82, 96], ⟨369, false, (116187/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [61, 95, 38, 104, 105, 45], ⟨146, true, (2258/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [62, 96, 39, 105, 61, 97, 72], ⟨569, true, (139601/1000000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (139601/1000000)⟩, ⟨146, true, (2258/15625)⟩, ⟨369, false, (116187/250000)⟩, ⟨356, false, (234303/1000000)⟩, ⟨346, true, (97049/1000000)⟩, ⟨567, true, (3019/20000)⟩, ⟨179, true, (4603/40000)⟩, ⟨456, true, (1189/12500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [63, 97, 40, 106, 104, 24], ⟨679, false, (243481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 54, 23, 107, 109, 103, 59], ⟨368, true, (96543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [90, 76, 106, 28, 38, 23], ⟨278, true, (90697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 77, 107, 29, 111, 105, 61], ⟨378, true, (107821/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [81, 97, 44, 52, 71, 55, 57], ⟨479, true, (48731/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [82, 98, 45, 53, 67, 100, 5], ⟨579, true, (137573/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [31, 74, 110, 46, 122, 70, 116], ⟨17, true, (31513/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [32, 75, 111, 47, 34, 14, 105], ⟨457, true, (19533/125000)⟩⟩]
def state52 : List Endpoint := [⟨457, true, (19533/125000)⟩, ⟨17, true, (31513/250000)⟩, ⟨579, true, (137573/1000000)⟩, ⟨479, true, (48731/200000)⟩, ⟨378, true, (107821/1000000)⟩, ⟨278, true, (90697/500000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨679, false, (243481/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨457, true, (19533/125000)⟩, ⟨17, true, (31513/250000)⟩, ⟨579, true, (137573/1000000)⟩, ⟨479, true, (48731/200000)⟩, ⟨378, true, (107821/1000000)⟩, ⟨278, true, (90697/500000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨679, false, (243481/1000000)⟩, ⟨569, true, (139601/1000000)⟩, ⟨146, true, (2258/15625)⟩, ⟨369, false, (116187/250000)⟩, ⟨356, false, (234303/1000000)⟩, ⟨346, true, (97049/1000000)⟩, ⟨567, true, (3019/20000)⟩, ⟨179, true, (4603/40000)⟩, ⟨456, true, (1189/12500)⟩, ⟨136, false, (296419/500000)⟩, ⟨236, false, (241093/500000)⟩, ⟨135, false, (136917/200000)⟩, ⟨134, false, (864399/1000000)⟩, ⟨578, true, (104501/500000)⟩, ⟨357, true, (104687/500000)⟩, ⟨123, true, (142913/1000000)⟩, ⟨489, true, (43407/100000)⟩, ⟨349, true, (100619/200000)⟩, ⟨347, true, (19159/50000)⟩, ⟨479, false, (98637/250000)⟩, ⟨269, false, (1923/3125)⟩, ⟨247, true, (388947/1000000)⟩, ⟨239, true, (362667/1000000)⟩, ⟨234, false, (153547/250000)⟩, ⟨34, true, (60333/125000)⟩, ⟨24, true, (114547/250000)⟩, ⟨14, false, (339801/500000)⟩, ⟨789, true, (50603/500000)⟩, ⟨248, true, (34291/200000)⟩, ⟨168, true, (274527/1000000)⟩, ⟨15, true, (143103/1000000)⟩, ⟨258, true, (253591/1000000)⟩, ⟨256, true, (179569/1000000)⟩, ⟨356, true, (124307/1000000)⟩, ⟨147, true, (149821/1000000)⟩, ⟨78, true, (5791/40000)⟩, ⟨149, true, (153059/1000000)⟩, ⟨359, true, (257899/1000000)⟩, ⟨469, true, (33627/200000)⟩, ⟨389, true, (126401/1000000)⟩, ⟨259, true, (40257/125000)⟩, ⟨249, true, (741303/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 32, 33, 34, 36, 37, 38, 39, 40, 41, 44, 45, 47, 49, 51, 52, 55, 58, 59, 60, 61, 66, 70, 75, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [57, 15, 40, 12, 29, 48, 47], ⟨269, true, (442693/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [20, 42, 72, 26, 58, 53], ⟨457, false, (21503/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [57, 67, 69, 17, 33, 88, 87], ⟨36, true, (73463/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [58, 68, 70, 18, 60, 76], ⟨346, false, (214659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [59, 69, 71, 19, 29, 25, 8], ⟨367, true, (9937/50000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [60, 70, 72, 20, 29, 49, 51], ⟨369, true, (62247/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [61, 71, 73, 21, 9, 8, 40], ⟨679, true, (7217/50000)⟩⟩, ⟨.polynomial 73, [75, 0], ⟨249, true, (74419/100000)⟩⟩]
def state53 : List Endpoint := [⟨249, true, (74419/100000)⟩, ⟨679, true, (7217/50000)⟩, ⟨369, true, (62247/250000)⟩, ⟨367, true, (9937/50000)⟩, ⟨346, false, (214659/1000000)⟩, ⟨36, true, (73463/250000)⟩, ⟨457, false, (21503/62500)⟩, ⟨269, true, (442693/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 75, [91, 90, 8], ⟨45, true, (42783/125000)⟩⟩, ⟨.polynomial 76, [92, 10, 50], ⟨14, true, (368873/1000000)⟩⟩, ⟨.polynomial 78, [92, 90, 23], ⟨56, true, (6739/20000)⟩⟩, ⟨.polynomial 107, [93, 53, 31], ⟨58, true, (446777/1000000)⟩⟩, ⟨.polynomial 79, [13, 92, 76], ⟨16, true, (78013/250000)⟩⟩, ⟨.polynomial 123, [90, 52, 28], ⟨245, true, (367689/1000000)⟩⟩, ⟨.polynomial 3, [73, 89, 17], ⟨247, false, (1687/3125)⟩⟩, ⟨.polynomial 82, [91, 90, 17], ⟨259, true, (323573/1000000)⟩⟩]
def state54 : List Endpoint := [⟨259, true, (323573/1000000)⟩, ⟨247, false, (1687/3125)⟩, ⟨245, true, (367689/1000000)⟩, ⟨16, true, (78013/250000)⟩, ⟨58, true, (446777/1000000)⟩, ⟨56, true, (6739/20000)⟩, ⟨14, true, (368873/1000000)⟩, ⟨45, true, (42783/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [21, 91, 50], ⟨289, true, (939/2500)⟩⟩, ⟨.polynomial 108, [29, 57, 32], ⟨345, true, (79119/250000)⟩⟩, ⟨.polynomial 84, [30, 13, 86], ⟨347, true, (388789/1000000)⟩⟩, ⟨.polynomial 85, [31, 13, 64], ⟨349, true, (128543/250000)⟩⟩, ⟨.polynomial 131, [91, 15, 84], ⟨136, true, (19237/50000)⟩⟩, ⟨.polynomial 86, [92, 91, 35], ⟨139, true, (12043/40000)⟩⟩, ⟨.polynomial 124, [37, 89, 87], ⟨458, true, (1757/6250)⟩⟩, ⟨.polynomial 87, [32, 90, 59], ⟨148, true, (512039/1000000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (512039/1000000)⟩, ⟨458, true, (1757/6250)⟩, ⟨139, true, (12043/40000)⟩, ⟨136, true, (19237/50000)⟩, ⟨349, true, (128543/250000)⟩, ⟨347, true, (388789/1000000)⟩, ⟨345, true, (79119/250000)⟩, ⟨289, true, (939/2500)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 89, [103, 16, 53, 59, 82], ⟨234, true, (9369/62500)⟩⟩, ⟨.polynomial 125, [53, 8, 60, 100, 84], ⟨278, true, (36973/200000)⟩⟩, ⟨.polynomial 9, [48, 99, 105, 100, 56], ⟨138, true, (31681/250000)⟩⟩, ⟨.polynomial 90, [106, 7, 56, 100, 57], ⟨389, true, (13277/100000)⟩⟩, ⟨.polynomial 91, [100, 34, 68, 1, 44], ⟨358, true, (22771/200000)⟩⟩, ⟨.polynomial 109, [20, 106, 113, 15, 92], ⟨456, true, (95689/1000000)⟩⟩, ⟨.polynomial 92, [5, 39, 107, 104, 90], ⟨346, true, (98351/1000000)⟩⟩, ⟨.polynomial 126, [17, 74, 109, 100, 90], ⟨145, true, (34461/250000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (34461/250000)⟩, ⟨346, true, (98351/1000000)⟩, ⟨456, true, (95689/1000000)⟩, ⟨358, true, (22771/200000)⟩, ⟨389, true, (13277/100000)⟩, ⟨138, true, (31681/250000)⟩, ⟨278, true, (36973/200000)⟩, ⟨234, true, (9369/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 127, [110, 100, 109, 73, 17], ⟨146, true, (145367/1000000)⟩⟩, ⟨.polynomial 110, [110, 36, 25, 101, 18], ⟨469, true, (170179/1000000)⟩⟩, ⟨.polynomial 94, [25, 100, 71, 103, 86], ⟨59, true, (147513/1000000)⟩⟩, ⟨.polynomial 17, [17, 101, 107, 104, 87], ⟨359, true, (259079/1000000)⟩⟩, ⟨.polynomial 18, [123, 79, 117, 114, 69], ⟨129, true, (23183/200000)⟩⟩, ⟨.polynomial 19, [111, 103, 15, 5, 55], ⟨149, true, (154901/1000000)⟩⟩, ⟨.polynomial 132, [121, 59, 120, 19, 36], ⟨37, true, (16169/100000)⟩⟩, ⟨.polynomial 20, [67, 109, 114, 20, 65], ⟨237, true, (91661/500000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (91661/500000)⟩, ⟨37, true, (16169/100000)⟩, ⟨149, true, (154901/1000000)⟩, ⟨129, true, (23183/200000)⟩, ⟨359, true, (259079/1000000)⟩, ⟨59, true, (147513/1000000)⟩, ⟨469, true, (170179/1000000)⟩, ⟨146, true, (145367/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 99, [68, 54, 115, 81, 66], ⟨127, true, (37189/250000)⟩⟩, ⟨.polynomial 128, [25, 64, 24, 110, 100], ⟨589, true, (200097/1000000)⟩⟩, ⟨.polynomial 133, [107, 3, 48, 124, 13, 122, 53], ⟨78, true, (147689/1000000)⟩⟩, ⟨.polynomial 23, [10, 118, 107, 35, 111, 6, 70], ⟨147, true, (75979/500000)⟩⟩, ⟨.polynomial 113, [57, 117, 64, 13, 109, 25, 101], ⟨678, true, (76237/500000)⟩⟩, ⟨.polynomial 134, [111, 14, 7, 85, 114, 24, 55], ⟨145, true, (69051/500000)⟩⟩, ⟨.polynomial 114, [78, 117, 36, 6, 133, 27, 106], ⟨37, true, (167019/1000000)⟩⟩, ⟨.polynomial 29, [112, 121, 53, 1, 18, 14, 101], ⟨356, true, (125401/1000000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (125401/1000000)⟩, ⟨37, true, (167019/1000000)⟩, ⟨145, true, (69051/500000)⟩, ⟨678, true, (76237/500000)⟩, ⟨147, true, (75979/500000)⟩, ⟨78, true, (147689/1000000)⟩, ⟨589, true, (200097/1000000)⟩, ⟨127, true, (37189/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨356, true, (125401/1000000)⟩, ⟨37, true, (167019/1000000)⟩, ⟨145, true, (69051/500000)⟩, ⟨678, true, (76237/500000)⟩, ⟨147, true, (75979/500000)⟩, ⟨78, true, (147689/1000000)⟩, ⟨589, true, (200097/1000000)⟩, ⟨127, true, (37189/250000)⟩, ⟨237, true, (91661/500000)⟩, ⟨149, true, (154901/1000000)⟩, ⟨359, true, (259079/1000000)⟩, ⟨59, true, (147513/1000000)⟩, ⟨469, true, (170179/1000000)⟩, ⟨146, true, (145367/1000000)⟩, ⟨346, true, (98351/1000000)⟩, ⟨456, true, (95689/1000000)⟩, ⟨358, true, (22771/200000)⟩, ⟨389, true, (13277/100000)⟩, ⟨138, true, (31681/250000)⟩, ⟨278, true, (36973/200000)⟩, ⟨234, true, (9369/62500)⟩, ⟨148, true, (512039/1000000)⟩, ⟨458, true, (1757/6250)⟩, ⟨139, true, (12043/40000)⟩, ⟨349, true, (128543/250000)⟩, ⟨345, true, (79119/250000)⟩, ⟨289, true, (939/2500)⟩, ⟨259, true, (323573/1000000)⟩, ⟨247, false, (1687/3125)⟩, ⟨245, true, (367689/1000000)⟩, ⟨16, true, (78013/250000)⟩, ⟨58, true, (446777/1000000)⟩, ⟨56, true, (6739/20000)⟩, ⟨14, true, (368873/1000000)⟩, ⟨45, true, (42783/125000)⟩, ⟨249, true, (74419/100000)⟩, ⟨679, true, (7217/50000)⟩, ⟨369, true, (62247/250000)⟩, ⟨367, true, (9937/50000)⟩, ⟨346, false, (214659/1000000)⟩, ⟨36, true, (73463/250000)⟩, ⟨269, true, (442693/1000000)⟩, ⟨579, true, (137573/1000000)⟩, ⟨479, true, (48731/200000)⟩, ⟨368, true, (96543/1000000)⟩, ⟨679, false, (243481/1000000)⟩, ⟨569, true, (139601/1000000)⟩, ⟨369, false, (116187/250000)⟩, ⟨567, true, (3019/20000)⟩, ⟨179, true, (4603/40000)⟩, ⟨236, false, (241093/500000)⟩, ⟨134, false, (864399/1000000)⟩, ⟨578, true, (104501/500000)⟩, ⟨479, false, (98637/250000)⟩, ⟨247, true, (388947/1000000)⟩, ⟨239, true, (362667/1000000)⟩, ⟨24, true, (114547/250000)⟩, ⟨248, true, (34291/200000)⟩, ⟨258, true, (253591/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 50, 51, 54, 55, 56, 58, 61, 62, 65, 67, 68, 74, 76, 77, 80, 83, 86, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 30, [57, 46, 26, 15, 35, 75, 63], ⟨256, true, (37087/200000)⟩⟩, ⟨.polynomial 31, [57, 76, 88, 32, 95, 59, 66], ⟨26, true, (27947/100000)⟩⟩, ⟨.polynomial 32, [22, 8, 37, 18, 57, 24, 68], ⟨258, true, (4101/15625)⟩⟩, ⟨.polynomial 33, [90, 55, 81, 0, 57, 78, 68], ⟨267, true, (207551/1000000)⟩⟩, ⟨.polynomial 129, [80, 94, 95, 52, 15, 78, 49], ⟨15, true, (149523/1000000)⟩⟩, ⟨.polynomial 41, [7, 49, 87, 82, 89, 80, 72], ⟨168, true, (17203/62500)⟩⟩, ⟨.polynomial 135, [85, 50, 16, 83, 30, 81, 73], ⟨689, true, (87163/500000)⟩⟩, ⟨.polynomial 118, [27, 0, 90, 48, 96, 19, 54], ⟨248, true, (178869/1000000)⟩⟩]
def state59 : List Endpoint := [⟨248, true, (178869/1000000)⟩, ⟨689, true, (87163/500000)⟩, ⟨168, true, (17203/62500)⟩, ⟨15, true, (149523/1000000)⟩, ⟨267, true, (207551/1000000)⟩, ⟨258, true, (4101/15625)⟩, ⟨26, true, (27947/100000)⟩, ⟨256, true, (37087/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 119, [64, 57, 41, 93, 105, 51, 78], ⟨79, true, (125147/1000000)⟩⟩, ⟨.polynomial 102, [29, 51, 34, 94, 38, 89, 62], ⟨235, true, (42707/200000)⟩⟩, ⟨.polynomial 120, [31, 90, 28, 53, 93, 59, 61], ⟨789, true, (103191/1000000)⟩⟩, ⟨.polynomial 103, [67, 71, 81], ⟨14, false, (667307/1000000)⟩⟩, ⟨.polynomial 44, [10, 106, 99], ⟨24, true, (46547/100000)⟩⟩, ⟨.polynomial 45, [53, 107, 27], ⟨34, true, (485203/1000000)⟩⟩, ⟨.polynomial 104, [64, 101, 53], ⟨234, false, (120769/200000)⟩⟩, ⟨.polynomial 50, [23, 100, 95], ⟨239, true, (184661/500000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (184661/500000)⟩, ⟨234, false, (120769/200000)⟩, ⟨34, true, (485203/1000000)⟩, ⟨24, true, (46547/100000)⟩, ⟨14, false, (667307/1000000)⟩, ⟨789, true, (103191/1000000)⟩, ⟨235, true, (42707/200000)⟩, ⟨79, true, (125147/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 51, [103, 15, 31], ⟨245, true, (93531/250000)⟩⟩, ⟨.polynomial 52, [104, 13, 95], ⟨247, true, (393551/1000000)⟩⟩, ⟨.polynomial 53, [105, 87, 30], ⟨269, false, (153329/250000)⟩⟩, ⟨.polynomial 105, [1, 88, 104], ⟨479, false, (48743/125000)⟩⟩, ⟨.polynomial 54, [27, 16, 94], ⟨126, true, (449307/1000000)⟩⟩, ⟨.polynomial 130, [17, 106, 57], ⟨269, true, (444891/1000000)⟩⟩, ⟨.polynomial 121, [41, 107, 11], ⟨289, true, (5954/15625)⟩⟩, ⟨.polynomial 55, [37, 23, 38], ⟨345, true, (319441/1000000)⟩⟩]
def state61 : List Endpoint := [⟨345, true, (319441/1000000)⟩, ⟨289, true, (5954/15625)⟩, ⟨269, true, (444891/1000000)⟩, ⟨126, true, (449307/1000000)⟩, ⟨479, false, (48743/125000)⟩, ⟨269, false, (153329/250000)⟩, ⟨247, true, (393551/1000000)⟩, ⟨245, true, (93531/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨345, true, (319441/1000000)⟩, ⟨289, true, (5954/15625)⟩, ⟨269, true, (444891/1000000)⟩, ⟨126, true, (449307/1000000)⟩, ⟨479, false, (48743/125000)⟩, ⟨269, false, (153329/250000)⟩, ⟨247, true, (393551/1000000)⟩, ⟨245, true, (93531/250000)⟩, ⟨239, true, (184661/500000)⟩, ⟨234, false, (120769/200000)⟩, ⟨34, true, (485203/1000000)⟩, ⟨24, true, (46547/100000)⟩, ⟨14, false, (667307/1000000)⟩, ⟨789, true, (103191/1000000)⟩, ⟨235, true, (42707/200000)⟩, ⟨79, true, (125147/1000000)⟩, ⟨248, true, (178869/1000000)⟩, ⟨689, true, (87163/500000)⟩, ⟨168, true, (17203/62500)⟩, ⟨15, true, (149523/1000000)⟩, ⟨267, true, (207551/1000000)⟩, ⟨258, true, (4101/15625)⟩, ⟨26, true, (27947/100000)⟩, ⟨256, true, (37087/200000)⟩, ⟨356, true, (125401/1000000)⟩, ⟨37, true, (167019/1000000)⟩, ⟨145, true, (69051/500000)⟩, ⟨678, true, (76237/500000)⟩, ⟨147, true, (75979/500000)⟩, ⟨78, true, (147689/1000000)⟩, ⟨127, true, (37189/250000)⟩, ⟨149, true, (154901/1000000)⟩, ⟨359, true, (259079/1000000)⟩, ⟨469, true, (170179/1000000)⟩, ⟨146, true, (145367/1000000)⟩, ⟨346, true, (98351/1000000)⟩, ⟨389, true, (13277/100000)⟩, ⟨234, true, (9369/62500)⟩, ⟨139, true, (12043/40000)⟩, ⟨259, true, (323573/1000000)⟩, ⟨247, false, (1687/3125)⟩, ⟨16, true, (78013/250000)⟩, ⟨56, true, (6739/20000)⟩, ⟨45, true, (42783/125000)⟩, ⟨249, true, (74419/100000)⟩, ⟨679, true, (7217/50000)⟩, ⟨369, true, (62247/250000)⟩, ⟨367, true, (9937/50000)⟩, ⟨579, true, (137573/1000000)⟩, ⟨479, true, (48731/200000)⟩, ⟨569, true, (139601/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 41, 44, 47, 51, 52, 54, 56, 58, 59, 60, 61, 62, 66, 67, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [35, 47, 70], ⟨347, true, (390091/1000000)⟩⟩, ⟨.polynomial 57, [36, 47, 34], ⟨349, true, (258759/500000)⟩⟩, ⟨.polynomial 58, [72, 71, 29], ⟨478, true, (169237/500000)⟩⟩, ⟨.polynomial 122, [72, 36, 20], ⟨489, true, (87501/200000)⟩⟩, ⟨.polynomial 66, [3, 63], ⟨357, true, (4263/20000)⟩⟩, ⟨.polynomial 67, [2, 62], ⟨578, true, (105457/500000)⟩⟩, ⟨.polynomial 136, [43], ⟨123, true, (9369/62500)⟩⟩, ⟨.polynomial 68, [26], ⟨13, true, (149523/1000000)⟩⟩]
def state62 : List Endpoint := [⟨13, true, (149523/1000000)⟩, ⟨123, true, (9369/62500)⟩, ⟨578, true, (105457/500000)⟩, ⟨357, true, (4263/20000)⟩, ⟨489, true, (87501/200000)⟩, ⟨478, true, (169237/500000)⟩, ⟨349, true, (258759/500000)⟩, ⟨347, true, (390091/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 69, [34], ⟨134, false, (430949/500000)⟩⟩, ⟨.polynomial 70, [9], ⟨135, false, (680559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [75, 89, 96, 32, 63, 19], ⟨236, false, (474631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [76, 90, 97, 33, 3, 4, 2], ⟨136, false, (589203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [77, 91, 98, 34, 55, 19], ⟨456, true, (24139/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 8, 97, 38, 96, 51, 81], ⟨179, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [77, 86, 29, 39, 56, 38, 64], ⟨567, true, (38093/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 49, 18, 94, 52, 91], ⟨346, true, (49249/500000)⟩⟩]
def state63 : List Endpoint := [⟨346, true, (49249/500000)⟩, ⟨567, true, (38093/250000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨456, true, (24139/250000)⟩, ⟨136, false, (589203/1000000)⟩, ⟨236, false, (474631/1000000)⟩, ⟨135, false, (680559/1000000)⟩, ⟨134, false, (430949/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [56, 86, 36, 95, 30, 75, 11], ⟨356, false, (115319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [57, 87, 37, 96, 25, 75, 89], ⟨369, false, (92293/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [58, 88, 38, 97, 98, 46], ⟨146, true, (29147/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [59, 89, 39, 98, 58, 90, 67], ⟨569, true, (351/2500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [60, 90, 40, 99, 97, 24], ⟨679, false, (239569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 54, 23, 100, 102, 96, 57], ⟨368, true, (97219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [83, 71, 99, 28, 38, 23], ⟨278, true, (7603/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 72, 100, 29, 104, 98, 59], ⟨378, true, (13857/125000)⟩⟩]
def state64 : List Endpoint := [⟨378, true, (13857/125000)⟩, ⟨278, true, (7603/40000)⟩, ⟨368, true, (97219/1000000)⟩, ⟨679, false, (239569/1000000)⟩, ⟨569, true, (351/2500)⟩, ⟨146, true, (29147/200000)⟩, ⟨369, false, (92293/200000)⟩, ⟨356, false, (115319/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [75, 90, 44, 54, 17, 12], ⟨137, false, (284869/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [76, 91, 45, 55, 69, 56, 58], ⟨479, true, (30729/125000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [77, 92, 46, 56, 65, 94, 6], ⟨579, true, (27679/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [32, 72, 104, 47, 116, 68, 110], ⟨17, true, (25243/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [33, 73, 105, 48, 35, 15, 99], ⟨457, true, (159699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [88, 16, 53, 13, 37, 73, 68], ⟨269, true, (111691/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [87, 97, 99, 17, 40, 118, 117], ⟨36, true, (58893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [88, 98, 100, 18, 90, 106], ⟨346, false, (26573/125000)⟩⟩]
def state65 : List Endpoint := [⟨346, false, (26573/125000)⟩, ⟨36, true, (58893/200000)⟩, ⟨269, true, (111691/250000)⟩, ⟨457, true, (159699/1000000)⟩, ⟨17, true, (25243/200000)⟩, ⟨579, true, (27679/200000)⟩, ⟨479, true, (30729/125000)⟩, ⟨137, false, (284869/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨346, false, (26573/125000)⟩, ⟨36, true, (58893/200000)⟩, ⟨269, true, (111691/250000)⟩, ⟨457, true, (159699/1000000)⟩, ⟨17, true, (25243/200000)⟩, ⟨579, true, (27679/200000)⟩, ⟨479, true, (30729/125000)⟩, ⟨137, false, (284869/1000000)⟩, ⟨378, true, (13857/125000)⟩, ⟨278, true, (7603/40000)⟩, ⟨368, true, (97219/1000000)⟩, ⟨679, false, (239569/1000000)⟩, ⟨569, true, (351/2500)⟩, ⟨146, true, (29147/200000)⟩, ⟨369, false, (92293/200000)⟩, ⟨356, false, (115319/500000)⟩, ⟨346, true, (49249/500000)⟩, ⟨567, true, (38093/250000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨456, true, (24139/250000)⟩, ⟨136, false, (589203/1000000)⟩, ⟨236, false, (474631/1000000)⟩, ⟨135, false, (680559/1000000)⟩, ⟨134, false, (430949/500000)⟩, ⟨123, true, (9369/62500)⟩, ⟨578, true, (105457/500000)⟩, ⟨357, true, (4263/20000)⟩, ⟨489, true, (87501/200000)⟩, ⟨349, true, (258759/500000)⟩, ⟨347, true, (390091/1000000)⟩, ⟨479, false, (48743/125000)⟩, ⟨269, false, (153329/250000)⟩, ⟨247, true, (393551/1000000)⟩, ⟨239, true, (184661/500000)⟩, ⟨234, false, (120769/200000)⟩, ⟨24, true, (46547/100000)⟩, ⟨14, false, (667307/1000000)⟩, ⟨789, true, (103191/1000000)⟩, ⟨248, true, (178869/1000000)⟩, ⟨168, true, (17203/62500)⟩, ⟨15, true, (149523/1000000)⟩, ⟨258, true, (4101/15625)⟩, ⟨256, true, (37087/200000)⟩, ⟨356, true, (125401/1000000)⟩, ⟨37, true, (167019/1000000)⟩, ⟨147, true, (75979/500000)⟩, ⟨78, true, (147689/1000000)⟩, ⟨127, true, (37189/250000)⟩, ⟨149, true, (154901/1000000)⟩, ⟨359, true, (259079/1000000)⟩, ⟨469, true, (170179/1000000)⟩, ⟨389, true, (13277/100000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 36, 37, 38, 40, 41, 43, 44, 45, 48, 50, 51, 53, 55, 56, 57, 60, 61, 62, 63, 64, 65, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [58, 67, 69, 19, 29, 26, 8], ⟨367, true, (202889/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [59, 68, 70, 20, 29, 50, 52], ⟨369, true, (16003/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [60, 69, 71, 21, 8, 7, 39], ⟨679, true, (146091/1000000)⟩⟩, ⟨.polynomial 73, [73, 0], ⟨249, true, (745941/1000000)⟩⟩, ⟨.polynomial 75, [88, 87, 7], ⟨45, true, (345699/1000000)⟩⟩, ⟨.polynomial 76, [89, 9, 50], ⟨14, true, (371173/1000000)⟩⟩, ⟨.polynomial 78, [89, 87, 23], ⟨56, true, (84593/250000)⟩⟩, ⟨.polynomial 107, [90, 53, 32], ⟨58, true, (451603/1000000)⟩⟩]
def state66 : List Endpoint := [⟨58, true, (451603/1000000)⟩, ⟨56, true, (84593/250000)⟩, ⟨14, true, (371173/1000000)⟩, ⟨45, true, (345699/1000000)⟩, ⟨249, true, (745941/1000000)⟩, ⟨679, true, (146091/1000000)⟩, ⟨369, true, (16003/62500)⟩, ⟨367, true, (202889/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 79, [12, 89, 74], ⟨16, true, (62443/200000)⟩⟩, ⟨.polynomial 123, [88, 51, 28], ⟨245, true, (374991/1000000)⟩⟩, ⟨.polynomial 137, [42, 57, 55], ⟨124, true, (138853/200000)⟩⟩, ⟨.polynomial 3, [73, 88, 17], ⟨247, false, (537663/1000000)⟩⟩, ⟨.polynomial 82, [90, 89, 17], ⟨259, true, (64879/200000)⟩⟩, ⟨.polynomial 83, [22, 90, 50], ⟨289, true, (193133/500000)⟩⟩, ⟨.polynomial 108, [30, 57, 33], ⟨345, true, (64091/200000)⟩⟩, ⟨.polynomial 84, [31, 14, 85], ⟨347, true, (394387/1000000)⟩⟩]
def state67 : List Endpoint := [⟨347, true, (394387/1000000)⟩, ⟨345, true, (64091/200000)⟩, ⟨289, true, (193133/500000)⟩, ⟨259, true, (64879/200000)⟩, ⟨247, false, (537663/1000000)⟩, ⟨124, true, (138853/200000)⟩, ⟨245, true, (374991/1000000)⟩, ⟨16, true, (62443/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 85, [32, 14, 66], ⟨349, true, (20989/40000)⟩⟩, ⟨.polynomial 131, [90, 16, 83], ⟨136, true, (388889/1000000)⟩⟩, ⟨.polynomial 86, [91, 90, 36], ⟨139, true, (301077/1000000)⟩⟩, ⟨.polynomial 124, [38, 88, 86], ⟨458, true, (70639/250000)⟩⟩, ⟨.polynomial 87, [33, 89, 59], ⟨148, true, (513983/1000000)⟩⟩, ⟨.polynomial 89, [101, 17, 54, 59, 82], ⟨234, true, (38629/250000)⟩⟩, ⟨.polynomial 125, [54, 8, 60, 99, 84], ⟨278, true, (96207/500000)⟩⟩, ⟨.polynomial 9, [47, 98, 103, 99, 57], ⟨138, true, (32493/250000)⟩⟩]
def state68 : List Endpoint := [⟨138, true, (32493/250000)⟩, ⟨278, true, (96207/500000)⟩, ⟨234, true, (38629/250000)⟩, ⟨148, true, (513983/1000000)⟩, ⟨458, true, (70639/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨136, true, (388889/1000000)⟩, ⟨349, true, (20989/40000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 90, [104, 7, 57, 99, 58], ⟨389, true, (68847/500000)⟩⟩, ⟨.polynomial 91, [99, 35, 68, 1, 45], ⟨358, true, (116099/1000000)⟩⟩, ⟨.polynomial 109, [21, 105, 111, 16, 91], ⟨456, true, (6071/62500)⟩⟩, ⟨.polynomial 92, [5, 40, 106, 103, 90], ⟨346, true, (99327/1000000)⟩⟩, ⟨.polynomial 126, [18, 76, 17, 99, 90], ⟨145, true, (4373/31250)⟩⟩, ⟨.polynomial 127, [18, 99, 108, 74, 17], ⟨146, true, (146371/1000000)⟩⟩, ⟨.polynomial 110, [109, 36, 26, 100, 18], ⟨469, true, (171547/1000000)⟩⟩, ⟨.polynomial 94, [26, 99, 71, 102, 86], ⟨59, true, (37627/250000)⟩⟩]
def state69 : List Endpoint := [⟨59, true, (37627/250000)⟩, ⟨469, true, (171547/1000000)⟩, ⟨146, true, (146371/1000000)⟩, ⟨145, true, (4373/31250)⟩, ⟨346, true, (99327/1000000)⟩, ⟨456, true, (6071/62500)⟩, ⟨358, true, (116099/1000000)⟩, ⟨389, true, (68847/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 17, [17, 100, 106, 103, 87], ⟨359, true, (260289/1000000)⟩⟩, ⟨.polynomial 18, [121, 81, 115, 22, 69], ⟨129, true, (14793/125000)⟩⟩, ⟨.polynomial 19, [110, 102, 15, 5, 56], ⟨149, true, (156743/1000000)⟩⟩, ⟨.polynomial 20, [67, 107, 112, 19, 65], ⟨237, true, (187919/1000000)⟩⟩, ⟨.polynomial 99, [68, 54, 113, 81, 66], ⟨127, true, (76191/500000)⟩⟩, ⟨.polynomial 128, [24, 64, 23, 108, 99], ⟨589, true, (202907/1000000)⟩⟩, ⟨.polynomial 133, [105, 82, 48, 121, 12, 119, 53], ⟨78, true, (153363/1000000)⟩⟩, ⟨.polynomial 23, [9, 116, 105, 35, 109, 5, 70], ⟨147, true, (613/4000)⟩⟩]
def state70 : List Endpoint := [⟨147, true, (613/4000)⟩, ⟨78, true, (153363/1000000)⟩, ⟨589, true, (202907/1000000)⟩, ⟨127, true, (76191/500000)⟩, ⟨237, true, (187919/1000000)⟩, ⟨149, true, (156743/1000000)⟩, ⟨129, true, (14793/125000)⟩, ⟨359, true, (260289/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 134, [108, 12, 5, 83, 111, 22, 54], ⟨145, true, (28197/200000)⟩⟩, ⟨.polynomial 114, [76, 114, 35, 5, 129, 25, 104], ⟨37, true, (170813/1000000)⟩⟩, ⟨.polynomial 29, [109, 118, 52, 1, 16, 12, 99], ⟨356, true, (25297/200000)⟩⟩, ⟨.polynomial 30, [81, 55, 29, 16, 39, 110, 99], ⟨256, true, (18963/100000)⟩⟩, ⟨.polynomial 31, [79, 111, 123, 36, 129, 85, 102], ⟨26, true, (284531/1000000)⟩⟩, ⟨.polynomial 32, [23, 7, 41, 19, 78, 25, 104], ⟨258, true, (134643/500000)⟩⟩, ⟨.polynomial 33, [125, 71, 116, 0, 78, 113, 104], ⟨267, true, (13173/62500)⟩⟩, ⟨.polynomial 129, [115, 128, 129, 64, 15, 113, 58], ⟨15, true, (153679/1000000)⟩⟩]
def state71 : List Endpoint := [⟨15, true, (153679/1000000)⟩, ⟨267, true, (13173/62500)⟩, ⟨258, true, (134643/500000)⟩, ⟨26, true, (284531/1000000)⟩, ⟨256, true, (18963/100000)⟩, ⟨356, true, (25297/200000)⟩, ⟨37, true, (170813/1000000)⟩, ⟨145, true, (28197/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨15, true, (153679/1000000)⟩, ⟨267, true, (13173/62500)⟩, ⟨258, true, (134643/500000)⟩, ⟨26, true, (284531/1000000)⟩, ⟨256, true, (18963/100000)⟩, ⟨356, true, (25297/200000)⟩, ⟨37, true, (170813/1000000)⟩, ⟨145, true, (28197/200000)⟩, ⟨147, true, (613/4000)⟩, ⟨78, true, (153363/1000000)⟩, ⟨127, true, (76191/500000)⟩, ⟨237, true, (187919/1000000)⟩, ⟨149, true, (156743/1000000)⟩, ⟨359, true, (260289/1000000)⟩, ⟨469, true, (171547/1000000)⟩, ⟨146, true, (146371/1000000)⟩, ⟨346, true, (99327/1000000)⟩, ⟨456, true, (6071/62500)⟩, ⟨389, true, (68847/500000)⟩, ⟨138, true, (32493/250000)⟩, ⟨278, true, (96207/500000)⟩, ⟨234, true, (38629/250000)⟩, ⟨148, true, (513983/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨349, true, (20989/40000)⟩, ⟨347, true, (394387/1000000)⟩, ⟨345, true, (64091/200000)⟩, ⟨259, true, (64879/200000)⟩, ⟨247, false, (537663/1000000)⟩, ⟨245, true, (374991/1000000)⟩, ⟨16, true, (62443/200000)⟩, ⟨56, true, (84593/250000)⟩, ⟨14, true, (371173/1000000)⟩, ⟨45, true, (345699/1000000)⟩, ⟨249, true, (745941/1000000)⟩, ⟨679, true, (146091/1000000)⟩, ⟨369, true, (16003/62500)⟩, ⟨367, true, (202889/1000000)⟩, ⟨346, false, (26573/125000)⟩, ⟨36, true, (58893/200000)⟩, ⟨269, true, (111691/250000)⟩, ⟨457, true, (159699/1000000)⟩, ⟨579, true, (27679/200000)⟩, ⟨479, true, (30729/125000)⟩, ⟨137, false, (284869/1000000)⟩, ⟨368, true, (97219/1000000)⟩, ⟨569, true, (351/2500)⟩, ⟨369, false, (92293/200000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨236, false, (474631/1000000)⟩, ⟨134, false, (430949/500000)⟩, ⟨357, true, (4263/20000)⟩, ⟨479, false, (48743/125000)⟩, ⟨247, true, (393551/1000000)⟩, ⟨24, true, (46547/100000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 58, 60, 62, 66, 69, 71, 74, 78, 80, 83, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 41, [7, 45, 77, 72, 79, 70, 63], ⟨168, true, (276053/1000000)⟩⟩, ⟨.polynomial 42, [42, 46, 52, 73, 26, 71, 64], ⟨678, true, (155223/1000000)⟩⟩, ⟨.polynomial 135, [76, 47, 15, 74, 26, 72, 65], ⟨689, true, (176819/1000000)⟩⟩, ⟨.polynomial 118, [24, 0, 81, 43, 86, 17, 50], ⟨248, true, (36763/200000)⟩⟩, ⟨.polynomial 119, [58, 52, 36, 84, 95, 47, 70], ⟨79, true, (126579/1000000)⟩⟩, ⟨.polynomial 102, [26, 47, 31, 85, 34, 80, 57], ⟨235, true, (2207/10000)⟩⟩, ⟨.polynomial 120, [28, 81, 25, 49, 84, 54, 56], ⟨789, true, (104947/1000000)⟩⟩, ⟨.polynomial 103, [61, 63, 73], ⟨14, false, (26401/40000)⟩⟩]
def state72 : List Endpoint := [⟨14, false, (26401/40000)⟩, ⟨789, true, (104947/1000000)⟩, ⟨235, true, (2207/10000)⟩, ⟨79, true, (126579/1000000)⟩, ⟨248, true, (36763/200000)⟩, ⟨689, true, (176819/1000000)⟩, ⟨678, true, (155223/1000000)⟩, ⟨168, true, (276053/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 44, [11, 96, 90], ⟨24, true, (470531/1000000)⟩⟩, ⟨.polynomial 45, [48, 97, 25], ⟨34, true, (60849/125000)⟩⟩, ⟨.polynomial 104, [59, 92, 48], ⟨234, false, (118843/200000)⟩⟩, ⟨.polynomial 50, [22, 91, 86], ⟨239, true, (373919/1000000)⟩⟩, ⟨.polynomial 51, [94, 16, 29], ⟨245, true, (189883/500000)⟩⟩, ⟨.polynomial 138, [66, 23, 21], ⟨124, true, (699183/1000000)⟩⟩, ⟨.polynomial 52, [96, 15, 87], ⟨247, true, (12399/31250)⟩⟩, ⟨.polynomial 53, [97, 80, 29], ⟨269, false, (152987/250000)⟩⟩]
def state73 : List Endpoint := [⟨269, false, (152987/250000)⟩, ⟨247, true, (12399/31250)⟩, ⟨124, true, (699183/1000000)⟩, ⟨245, true, (189883/500000)⟩, ⟨239, true, (373919/1000000)⟩, ⟨234, false, (118843/200000)⟩, ⟨34, true, (60849/125000)⟩, ⟨24, true, (470531/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 105, [1, 81, 96], ⟨479, false, (386727/1000000)⟩⟩, ⟨.polynomial 54, [27, 18, 86], ⟨126, true, (9123/20000)⟩⟩, ⟨.polynomial 130, [19, 98, 53], ⟨269, true, (449859/1000000)⟩⟩, ⟨.polynomial 121, [39, 99, 12], ⟨289, true, (390361/1000000)⟩⟩, ⟨.polynomial 55, [36, 25, 37], ⟨345, true, (80737/250000)⟩⟩, ⟨.polynomial 56, [37, 58, 94], ⟨347, true, (24701/62500)⟩⟩, ⟨.polynomial 57, [38, 58, 36], ⟨349, true, (263461/500000)⟩⟩, ⟨.polynomial 58, [96, 95, 21], ⟨478, true, (341223/1000000)⟩⟩]
def state74 : List Endpoint := [⟨478, true, (341223/1000000)⟩, ⟨349, true, (263461/500000)⟩, ⟨347, true, (24701/62500)⟩, ⟨345, true, (80737/250000)⟩, ⟨289, true, (390361/1000000)⟩, ⟨269, true, (449859/1000000)⟩, ⟨126, true, (9123/20000)⟩, ⟨479, false, (386727/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 122, [96, 38, 21], ⟨489, true, (220683/500000)⟩⟩, ⟨.polynomial 66, [3, 88], ⟨357, true, (4319/20000)⟩⟩, ⟨.polynomial 67, [2, 87], ⟨578, true, (212627/1000000)⟩⟩, ⟨.polynomial 136, [48], ⟨123, true, (38629/250000)⟩⟩, ⟨.polynomial 69, [35], ⟨134, false, (171803/200000)⟩⟩, ⟨.polynomial 70, [8], ⟨135, false, (169263/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [98, 112, 118, 33, 87, 19], ⟨236, false, (467597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [99, 113, 119, 34, 64, 18], ⟨456, true, (4889/50000)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (4889/50000)⟩, ⟨236, false, (467597/1000000)⟩, ⟨135, false, (169263/250000)⟩, ⟨134, false, (171803/200000)⟩, ⟨123, true, (38629/250000)⟩, ⟨578, true, (212627/1000000)⟩, ⟨357, true, (4319/20000)⟩, ⟨489, true, (220683/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨456, true, (4889/50000)⟩, ⟨236, false, (467597/1000000)⟩, ⟨135, false, (169263/250000)⟩, ⟨134, false, (171803/200000)⟩, ⟨123, true, (38629/250000)⟩, ⟨578, true, (212627/1000000)⟩, ⟨357, true, (4319/20000)⟩, ⟨489, true, (220683/500000)⟩, ⟨349, true, (263461/500000)⟩, ⟨347, true, (24701/62500)⟩, ⟨289, true, (390361/1000000)⟩, ⟨269, true, (449859/1000000)⟩, ⟨126, true, (9123/20000)⟩, ⟨479, false, (386727/1000000)⟩, ⟨269, false, (152987/250000)⟩, ⟨247, true, (12399/31250)⟩, ⟨124, true, (699183/1000000)⟩, ⟨245, true, (189883/500000)⟩, ⟨239, true, (373919/1000000)⟩, ⟨234, false, (118843/200000)⟩, ⟨34, true, (60849/125000)⟩, ⟨24, true, (470531/1000000)⟩, ⟨14, false, (26401/40000)⟩, ⟨789, true, (104947/1000000)⟩, ⟨235, true, (2207/10000)⟩, ⟨79, true, (126579/1000000)⟩, ⟨248, true, (36763/200000)⟩, ⟨168, true, (276053/1000000)⟩, ⟨15, true, (153679/1000000)⟩, ⟨267, true, (13173/62500)⟩, ⟨258, true, (134643/500000)⟩, ⟨256, true, (18963/100000)⟩, ⟨356, true, (25297/200000)⟩, ⟨37, true, (170813/1000000)⟩, ⟨147, true, (613/4000)⟩, ⟨78, true, (153363/1000000)⟩, ⟨127, true, (76191/500000)⟩, ⟨149, true, (156743/1000000)⟩, ⟨359, true, (260289/1000000)⟩, ⟨469, true, (171547/1000000)⟩, ⟨146, true, (146371/1000000)⟩, ⟨389, true, (68847/500000)⟩, ⟨234, true, (38629/250000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨259, true, (64879/200000)⟩, ⟨247, false, (537663/1000000)⟩, ⟨16, true, (62443/200000)⟩, ⟨56, true, (84593/250000)⟩, ⟨249, true, (745941/1000000)⟩, ⟨679, true, (146091/1000000)⟩, ⟨579, true, (27679/200000)⟩, ⟨479, true, (30729/125000)⟩, ⟨137, false, (284869/1000000)⟩, ⟨569, true, (351/2500)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 50, 53, 55, 59, 60, 62, 63, 66, 67, 74, 75, 76, 78, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [67, 75, 25, 33, 47, 32, 53], ⟨567, true, (153501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 41, 13, 83, 43, 80], ⟨346, true, (1243/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [47, 75, 31, 84, 26, 65, 8], ⟨356, false, (227969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [48, 76, 32, 85, 7, 6, 55], ⟨136, false, (292197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [49, 77, 33, 86, 22, 66, 79], ⟨369, false, (114799/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [50, 78, 34, 87, 21, 39], ⟨146, true, (73723/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [51, 79, 35, 88, 50, 80, 56], ⟨569, true, (35219/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [52, 80, 36, 89, 87, 20], ⟨679, false, (29607/125000)⟩⟩]
def state76 : List Endpoint := [⟨679, false, (29607/125000)⟩, ⟨569, true, (35219/250000)⟩, ⟨146, true, (73723/500000)⟩, ⟨369, false, (114799/250000)⟩, ⟨136, false, (292197/500000)⟩, ⟨356, false, (227969/1000000)⟩, ⟨346, true, (1243/12500)⟩, ⟨567, true, (153501/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 47, 19, 90, 91, 86, 49], ⟨368, true, (48871/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [74, 60, 89, 24, 35, 19], ⟨278, true, (19621/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 61, 90, 25, 93, 88, 51], ⟨378, true, (113231/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [66, 80, 40, 47, 15, 7], ⟨137, false, (55737/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [67, 81, 41, 48, 60, 49, 51], ⟨479, true, (123817/500000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [68, 82, 42, 49, 57, 84, 6], ⟨579, true, (69453/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [28, 63, 94, 43, 105, 60, 99], ⟨17, true, (63157/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [29, 64, 95, 44, 32, 15, 89], ⟨457, true, (81093/500000)⟩⟩]
def state77 : List Endpoint := [⟨457, true, (81093/500000)⟩, ⟨17, true, (63157/500000)⟩, ⟨579, true, (69453/500000)⟩, ⟨479, true, (123817/500000)⟩, ⟨137, false, (55737/200000)⟩, ⟨378, true, (113231/1000000)⟩, ⟨278, true, (19621/100000)⟩, ⟨368, true, (48871/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [77, 86, 88, 16, 36, 106, 105], ⟨36, true, (4607/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [78, 87, 89, 17, 80, 95], ⟨346, false, (3294/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [79, 88, 90, 18, 27, 24, 7], ⟨367, true, (20603/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [80, 89, 91, 19, 27, 57, 60], ⟨369, true, (261157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [81, 90, 92, 20, 7, 6, 43], ⟨679, true, (73779/500000)⟩⟩, ⟨.polynomial 73, [94, 0], ⟨249, true, (46713/62500)⟩⟩, ⟨.polynomial 75, [109, 108, 6], ⟨45, true, (174093/500000)⟩⟩, ⟨.polynomial 76, [110, 8, 57], ⟨14, true, (93141/250000)⟩⟩]
def state78 : List Endpoint := [⟨14, true, (93141/250000)⟩, ⟨45, true, (174093/500000)⟩, ⟨249, true, (46713/62500)⟩, ⟨679, true, (73779/500000)⟩, ⟨369, true, (261157/1000000)⟩, ⟨367, true, (20603/100000)⟩, ⟨346, false, (3294/15625)⟩, ⟨36, true, (4607/15625)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 78, [110, 108, 23], ⟨56, true, (339501/1000000)⟩⟩, ⟨.polynomial 107, [111, 60, 30], ⟨58, true, (45899/100000)⟩⟩, ⟨.polynomial 79, [11, 110, 95], ⟨16, true, (156157/500000)⟩⟩, ⟨.polynomial 123, [109, 58, 27], ⟨245, true, (38041/100000)⟩⟩, ⟨.polynomial 137, [43, 64, 62], ⟨124, true, (439/625)⟩⟩, ⟨.polynomial 3, [94, 109, 16], ⟨247, false, (535861/1000000)⟩⟩, ⟨.polynomial 82, [111, 110, 16], ⟨259, true, (162453/500000)⟩⟩, ⟨.polynomial 139, [60, 111, 10], ⟨269, true, (225663/500000)⟩⟩]
def state79 : List Endpoint := [⟨269, true, (225663/500000)⟩, ⟨259, true, (162453/500000)⟩, ⟨247, false, (535861/1000000)⟩, ⟨124, true, (439/625)⟩, ⟨245, true, (38041/100000)⟩, ⟨16, true, (156157/500000)⟩, ⟨58, true, (45899/100000)⟩, ⟨56, true, (339501/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 83, [22, 112, 55], ⟨289, true, (394157/1000000)⟩⟩, ⟨.polynomial 108, [31, 65, 33], ⟨345, true, (64741/200000)⟩⟩, ⟨.polynomial 84, [32, 15, 107], ⟨347, true, (39847/100000)⟩⟩, ⟨.polynomial 85, [33, 15, 74], ⟨349, true, (33259/62500)⟩⟩, ⟨.polynomial 131, [112, 17, 105], ⟨136, true, (39203/100000)⟩⟩, ⟨.polynomial 124, [37, 109, 107], ⟨458, true, (14189/50000)⟩⟩, ⟨.polynomial 87, [32, 110, 65], ⟨148, true, (516499/1000000)⟩⟩, ⟨.polynomial 89, [122, 17, 57, 65, 103], ⟨234, true, (3943/25000)⟩⟩]
def state80 : List Endpoint := [⟨234, true, (3943/25000)⟩, ⟨148, true, (516499/1000000)⟩, ⟨458, true, (14189/50000)⟩, ⟨136, true, (39203/100000)⟩, ⟨349, true, (33259/62500)⟩, ⟨347, true, (39847/100000)⟩, ⟨345, true, (64741/200000)⟩, ⟨289, true, (394157/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨234, true, (3943/25000)⟩, ⟨148, true, (516499/1000000)⟩, ⟨458, true, (14189/50000)⟩, ⟨136, true, (39203/100000)⟩, ⟨349, true, (33259/62500)⟩, ⟨347, true, (39847/100000)⟩, ⟨345, true, (64741/200000)⟩, ⟨289, true, (394157/1000000)⟩, ⟨269, true, (225663/500000)⟩, ⟨259, true, (162453/500000)⟩, ⟨247, false, (535861/1000000)⟩, ⟨124, true, (439/625)⟩, ⟨245, true, (38041/100000)⟩, ⟨16, true, (156157/500000)⟩, ⟨58, true, (45899/100000)⟩, ⟨56, true, (339501/1000000)⟩, ⟨14, true, (93141/250000)⟩, ⟨45, true, (174093/500000)⟩, ⟨249, true, (46713/62500)⟩, ⟨679, true, (73779/500000)⟩, ⟨369, true, (261157/1000000)⟩, ⟨367, true, (20603/100000)⟩, ⟨346, false, (3294/15625)⟩, ⟨36, true, (4607/15625)⟩, ⟨457, true, (81093/500000)⟩, ⟨579, true, (69453/500000)⟩, ⟨479, true, (123817/500000)⟩, ⟨137, false, (55737/200000)⟩, ⟨368, true, (48871/500000)⟩, ⟨679, false, (29607/125000)⟩, ⟨569, true, (35219/250000)⟩, ⟨146, true, (73723/500000)⟩, ⟨369, false, (114799/250000)⟩, ⟨136, false, (292197/500000)⟩, ⟨356, false, (227969/1000000)⟩, ⟨567, true, (153501/1000000)⟩, ⟨236, false, (467597/1000000)⟩, ⟨135, false, (169263/250000)⟩, ⟨134, false, (171803/200000)⟩, ⟨123, true, (38629/250000)⟩, ⟨578, true, (212627/1000000)⟩, ⟨357, true, (4319/20000)⟩, ⟨489, true, (220683/500000)⟩, ⟨479, false, (386727/1000000)⟩, ⟨269, false, (152987/250000)⟩, ⟨247, true, (12399/31250)⟩, ⟨239, true, (373919/1000000)⟩, ⟨234, false, (118843/200000)⟩, ⟨24, true, (470531/1000000)⟩, ⟨14, false, (26401/40000)⟩, ⟨248, true, (36763/200000)⟩, ⟨15, true, (153679/1000000)⟩, ⟨258, true, (134643/500000)⟩, ⟨356, true, (25297/200000)⟩, ⟨37, true, (170813/1000000)⟩, ⟨147, true, (613/4000)⟩, ⟨149, true, (156743/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 53, 54, 55, 58, 59, 61, 62, 66, 68, 70, 72, 73, 74, 77, 83, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 125, [45, 7, 50, 84, 69], ⟨278, true, (197929/1000000)⟩⟩, ⟨.polynomial 9, [40, 83, 88, 84, 48], ⟨138, true, (83/625)⟩⟩, ⟨.polynomial 90, [89, 6, 48, 84, 49], ⟨389, true, (141807/1000000)⟩⟩, ⟨.polynomial 91, [84, 31, 56, 1, 36], ⟨358, true, (118387/1000000)⟩⟩, ⟨.polynomial 109, [21, 90, 96, 16, 76], ⟨456, true, (49101/500000)⟩⟩, ⟨.polynomial 92, [5, 36, 91, 88, 75], ⟨346, true, (12521/125000)⟩⟩, ⟨.polynomial 126, [18, 62, 17, 84, 75], ⟨145, true, (35639/250000)⟩⟩, ⟨.polynomial 127, [18, 84, 93, 62, 17], ⟨146, true, (297/2000)⟩⟩]
def state81 : List Endpoint := [⟨146, true, (297/2000)⟩, ⟨145, true, (35639/250000)⟩, ⟨346, true, (12521/125000)⟩, ⟨456, true, (49101/500000)⟩, ⟨358, true, (118387/1000000)⟩, ⟨389, true, (141807/1000000)⟩, ⟨138, true, (83/625)⟩, ⟨278, true, (197929/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 110, [94, 34, 26, 85, 18], ⟨469, true, (172691/1000000)⟩⟩, ⟨.polynomial 94, [26, 84, 60, 87, 71], ⟨59, true, (152527/1000000)⟩⟩, ⟨.polynomial 17, [16, 85, 91, 88, 72], ⟨359, true, (65319/250000)⟩⟩, ⟨.polynomial 18, [106, 67, 100, 22, 60], ⟨129, true, (3783/31250)⟩⟩, ⟨.polynomial 19, [95, 87, 69, 5, 49], ⟨149, true, (496/3125)⟩⟩, ⟨.polynomial 20, [58, 92, 97, 18, 56], ⟨237, true, (95619/500000)⟩⟩, ⟨.polynomial 99, [59, 72, 98, 69, 57], ⟨127, true, (77459/500000)⟩⟩, ⟨.polynomial 128, [24, 57, 22, 93, 84], ⟨589, true, (205431/1000000)⟩⟩]
def state82 : List Endpoint := [⟨589, true, (205431/1000000)⟩, ⟨127, true, (77459/500000)⟩, ⟨237, true, (95619/500000)⟩, ⟨149, true, (496/3125)⟩, ⟨129, true, (3783/31250)⟩, ⟨359, true, (65319/250000)⟩, ⟨59, true, (152527/1000000)⟩, ⟨469, true, (172691/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 133, [90, 70, 44, 106, 12, 104, 50], ⟨78, true, (157853/1000000)⟩⟩, ⟨.polynomial 23, [9, 101, 90, 35, 94, 5, 61], ⟨147, true, (154551/1000000)⟩⟩, ⟨.polynomial 140, [92, 22, 2, 12, 48, 100, 85], ⟨689, true, (89617/500000)⟩⟩, ⟨.polynomial 134, [94, 13, 6, 72, 97, 22, 51], ⟨145, true, (143403/1000000)⟩⟩, ⟨.polynomial 114, [68, 100, 36, 6, 115, 25, 90], ⟨37, true, (43373/250000)⟩⟩, ⟨.polynomial 29, [95, 104, 49, 1, 17, 13, 85], ⟨356, true, (31919/250000)⟩⟩, ⟨.polynomial 30, [72, 52, 29, 17, 40, 96, 85], ⟨256, true, (96327/500000)⟩⟩, ⟨.polynomial 31, [71, 97, 109, 37, 115, 75, 88], ⟨26, true, (289179/1000000)⟩⟩]
def state83 : List Endpoint := [⟨26, true, (289179/1000000)⟩, ⟨256, true, (96327/500000)⟩, ⟨356, true, (31919/250000)⟩, ⟨37, true, (43373/250000)⟩, ⟨145, true, (143403/1000000)⟩, ⟨689, true, (89617/500000)⟩, ⟨147, true, (154551/1000000)⟩, ⟨78, true, (157853/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 32, [24, 8, 42, 20, 70, 26, 90], ⟨258, true, (274961/1000000)⟩⟩, ⟨.polynomial 33, [111, 65, 102, 0, 70, 99, 90], ⟨267, true, (213327/1000000)⟩⟩, ⟨.polynomial 129, [101, 114, 115, 61, 16, 99, 55], ⟨15, true, (6267/40000)⟩⟩, ⟨.polynomial 41, [7, 55, 108, 103, 110, 101, 94], ⟨168, true, (138361/500000)⟩⟩, ⟨.polynomial 42, [52, 56, 69, 104, 33, 102, 95], ⟨678, true, (78653/500000)⟩⟩, ⟨.polynomial 118, [29, 10, 111, 37, 116, 20, 61], ⟨248, true, (93971/500000)⟩⟩, ⟨.polynomial 119, [78, 88, 46, 114, 125, 56, 100], ⟨79, true, (63791/500000)⟩⟩, ⟨.polynomial 102, [31, 56, 37, 115, 43, 110, 74], ⟨235, true, (9039/40000)⟩⟩]
def state84 : List Endpoint := [⟨235, true, (9039/40000)⟩, ⟨79, true, (63791/500000)⟩, ⟨248, true, (93971/500000)⟩, ⟨678, true, (78653/500000)⟩, ⟨168, true, (138361/500000)⟩, ⟨15, true, (6267/40000)⟩, ⟨267, true, (213327/1000000)⟩, ⟨258, true, (274961/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨235, true, (9039/40000)⟩, ⟨79, true, (63791/500000)⟩, ⟨248, true, (93971/500000)⟩, ⟨678, true, (78653/500000)⟩, ⟨168, true, (138361/500000)⟩, ⟨15, true, (6267/40000)⟩, ⟨267, true, (213327/1000000)⟩, ⟨258, true, (274961/1000000)⟩, ⟨26, true, (289179/1000000)⟩, ⟨256, true, (96327/500000)⟩, ⟨356, true, (31919/250000)⟩, ⟨37, true, (43373/250000)⟩, ⟨145, true, (143403/1000000)⟩, ⟨689, true, (89617/500000)⟩, ⟨147, true, (154551/1000000)⟩, ⟨78, true, (157853/1000000)⟩, ⟨127, true, (77459/500000)⟩, ⟨237, true, (95619/500000)⟩, ⟨149, true, (496/3125)⟩, ⟨359, true, (65319/250000)⟩, ⟨469, true, (172691/1000000)⟩, ⟨146, true, (297/2000)⟩, ⟨346, true, (12521/125000)⟩, ⟨456, true, (49101/500000)⟩, ⟨389, true, (141807/1000000)⟩, ⟨138, true, (83/625)⟩, ⟨278, true, (197929/1000000)⟩, ⟨234, true, (3943/25000)⟩, ⟨148, true, (516499/1000000)⟩, ⟨259, true, (162453/500000)⟩, ⟨247, false, (535861/1000000)⟩, ⟨16, true, (156157/500000)⟩, ⟨56, true, (339501/1000000)⟩, ⟨45, true, (174093/500000)⟩, ⟨249, true, (46713/62500)⟩, ⟨679, true, (73779/500000)⟩, ⟨369, true, (261157/1000000)⟩, ⟨367, true, (20603/100000)⟩, ⟨346, false, (3294/15625)⟩, ⟨36, true, (4607/15625)⟩, ⟨579, true, (69453/500000)⟩, ⟨479, true, (123817/500000)⟩, ⟨137, false, (55737/200000)⟩, ⟨569, true, (35219/250000)⟩, ⟨236, false, (467597/1000000)⟩, ⟨134, false, (171803/200000)⟩, ⟨247, true, (12399/31250)⟩, ⟨24, true, (470531/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 26, 27, 29, 30, 31, 32, 33, 41, 42, 45, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 62, 68, 70, 77, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 120, [28, 70, 25, 41, 73, 49, 45], ⟨789, true, (106659/1000000)⟩⟩, ⟨.polynomial 103, [48, 52, 62], ⟨14, false, (163741/250000)⟩⟩, ⟨.polynomial 44, [10, 85, 79], ⟨24, true, (475179/1000000)⟩⟩, ⟨.polynomial 45, [42, 86, 25], ⟨34, true, (30501/62500)⟩⟩, ⟨.polynomial 104, [48, 81, 42], ⟨234, false, (585413/1000000)⟩⟩, ⟨.polynomial 50, [22, 80, 75], ⟨239, true, (188619/500000)⟩⟩, ⟨.polynomial 51, [83, 15, 29], ⟨245, true, (23991/62500)⟩⟩, ⟨.polynomial 138, [53, 23, 21], ⟨124, true, (706237/1000000)⟩⟩]
def state85 : List Endpoint := [⟨124, true, (706237/1000000)⟩, ⟨245, true, (23991/62500)⟩, ⟨239, true, (188619/500000)⟩, ⟨234, false, (585413/1000000)⟩, ⟨34, true, (30501/62500)⟩, ⟨24, true, (475179/1000000)⟩, ⟨14, false, (163741/250000)⟩, ⟨789, true, (106659/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 52, [85, 14, 76], ⟨247, true, (399327/1000000)⟩⟩, ⟨.polynomial 53, [86, 69, 29], ⟨269, false, (152701/250000)⟩⟩, ⟨.polynomial 105, [1, 70, 85], ⟨479, false, (48021/125000)⟩⟩, ⟨.polynomial 54, [27, 17, 75], ⟨126, true, (92249/200000)⟩⟩, ⟨.polynomial 130, [18, 87, 47], ⟨269, true, (90777/200000)⟩⟩, ⟨.polynomial 121, [39, 88, 12], ⟨289, true, (99397/250000)⟩⟩, ⟨.polynomial 55, [36, 24, 37], ⟨345, true, (163023/500000)⟩⟩, ⟨.polynomial 56, [37, 52, 83], ⟨347, true, (199599/500000)⟩⟩]
def state86 : List Endpoint := [⟨347, true, (199599/500000)⟩, ⟨345, true, (163023/500000)⟩, ⟨289, true, (99397/250000)⟩, ⟨269, true, (90777/200000)⟩, ⟨126, true, (92249/200000)⟩, ⟨479, false, (48021/125000)⟩, ⟨269, false, (152701/250000)⟩, ⟨247, true, (399327/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 57, [38, 52, 36], ⟨349, true, (8344/15625)⟩⟩, ⟨.polynomial 58, [85, 84, 20], ⟨478, true, (171653/500000)⟩⟩, ⟨.polynomial 122, [85, 38, 31], ⟨489, true, (17797/40000)⟩⟩, ⟨.polynomial 66, [3, 77], ⟨357, true, (109063/500000)⟩⟩, ⟨.polynomial 67, [2, 76], ⟨578, true, (8557/40000)⟩⟩, ⟨.polynomial 136, [48], ⟨123, true, (3943/25000)⟩⟩, ⟨.polynomial 69, [34], ⟨134, false, (856597/1000000)⟩⟩, ⟨.polynomial 70, [8], ⟨135, false, (336977/500000)⟩⟩]
def state87 : List Endpoint := [⟨135, false, (336977/500000)⟩, ⟨134, false, (856597/1000000)⟩, ⟨123, true, (3943/25000)⟩, ⟨578, true, (8557/40000)⟩, ⟨357, true, (109063/500000)⟩, ⟨489, true, (17797/40000)⟩, ⟨478, true, (171653/500000)⟩, ⟨349, true, (8344/15625)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [87, 101, 107, 32, 76, 19], ⟨236, false, (461167/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [88, 102, 108, 33, 58, 18], ⟨456, true, (49333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [88, 96, 27, 37, 58, 36, 69], ⟨567, true, (154579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [88, 48, 15, 104, 54, 101], ⟨346, true, (50179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [58, 96, 34, 105, 28, 86, 8], ⟨356, false, (112941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [59, 97, 35, 106, 7, 6, 71], ⟨136, false, (290131/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [60, 98, 36, 107, 24, 87, 100], ⟨369, false, (114347/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [61, 99, 37, 108, 23, 45], ⟨146, true, (149391/1000000)⟩⟩]
def state88 : List Endpoint := [⟨146, true, (149391/1000000)⟩, ⟨369, false, (114347/250000)⟩, ⟨136, false, (290131/500000)⟩, ⟨356, false, (112941/500000)⟩, ⟨346, true, (50179/500000)⟩, ⟨567, true, (154579/1000000)⟩, ⟨456, true, (49333/500000)⟩, ⟨236, false, (461167/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [62, 100, 38, 109, 61, 101, 72], ⟨569, true, (70607/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [63, 101, 39, 110, 108, 22], ⟨679, false, (117341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [94, 54, 21, 111, 112, 107, 58], ⟨368, true, (49089/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [95, 76, 110, 26, 37, 21], ⟨278, true, (5027/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [96, 77, 111, 27, 114, 109, 60], ⟨378, true, (28809/250000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [87, 101, 43, 53, 15, 7], ⟨137, false, (17107/62500)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [88, 102, 44, 54, 72, 56, 58], ⟨479, true, (249389/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [89, 103, 45, 55, 68, 105, 6], ⟨579, true, (139259/1000000)⟩⟩]
def state89 : List Endpoint := [⟨579, true, (139259/1000000)⟩, ⟨479, true, (249389/1000000)⟩, ⟨137, false, (17107/62500)⟩, ⟨378, true, (28809/250000)⟩, ⟨278, true, (5027/25000)⟩, ⟨368, true, (49089/500000)⟩, ⟨679, false, (117341/500000)⟩, ⟨569, true, (70607/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨579, true, (139259/1000000)⟩, ⟨479, true, (249389/1000000)⟩, ⟨137, false, (17107/62500)⟩, ⟨378, true, (28809/250000)⟩, ⟨278, true, (5027/25000)⟩, ⟨368, true, (49089/500000)⟩, ⟨679, false, (117341/500000)⟩, ⟨569, true, (70607/500000)⟩, ⟨146, true, (149391/1000000)⟩, ⟨369, false, (114347/250000)⟩, ⟨136, false, (290131/500000)⟩, ⟨356, false, (112941/500000)⟩, ⟨346, true, (50179/500000)⟩, ⟨567, true, (154579/1000000)⟩, ⟨456, true, (49333/500000)⟩, ⟨236, false, (461167/1000000)⟩, ⟨135, false, (336977/500000)⟩, ⟨134, false, (856597/1000000)⟩, ⟨123, true, (3943/25000)⟩, ⟨578, true, (8557/40000)⟩, ⟨357, true, (109063/500000)⟩, ⟨489, true, (17797/40000)⟩, ⟨349, true, (8344/15625)⟩, ⟨347, true, (199599/500000)⟩, ⟨479, false, (48021/125000)⟩, ⟨269, false, (152701/250000)⟩, ⟨247, true, (399327/1000000)⟩, ⟨245, true, (23991/62500)⟩, ⟨239, true, (188619/500000)⟩, ⟨234, false, (585413/1000000)⟩, ⟨34, true, (30501/62500)⟩, ⟨24, true, (475179/1000000)⟩, ⟨14, false, (163741/250000)⟩, ⟨789, true, (106659/1000000)⟩, ⟨248, true, (93971/500000)⟩, ⟨168, true, (138361/500000)⟩, ⟨15, true, (6267/40000)⟩, ⟨267, true, (213327/1000000)⟩, ⟨258, true, (274961/1000000)⟩, ⟨256, true, (96327/500000)⟩, ⟨356, true, (31919/250000)⟩, ⟨37, true, (43373/250000)⟩, ⟨147, true, (154551/1000000)⟩, ⟨78, true, (157853/1000000)⟩, ⟨127, true, (77459/500000)⟩, ⟨149, true, (496/3125)⟩, ⟨359, true, (65319/250000)⟩, ⟨469, true, (172691/1000000)⟩, ⟨389, true, (141807/1000000)⟩, ⟨16, true, (156157/500000)⟩, ⟨679, true, (73779/500000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 47, 49, 50, 51, 54, 55, 56, 58, 59, 60, 64, 71, 75, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [25, 50, 78, 37, 89, 49, 83], ⟨17, true, (15799/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [26, 51, 79, 38, 28, 15, 73], ⟨457, true, (164127/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [61, 70, 72, 16, 32, 90, 89], ⟨36, true, (295143/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [62, 71, 73, 17, 64, 79], ⟨346, false, (3274/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [63, 72, 74, 18, 27, 24, 7], ⟨367, true, (208553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [64, 73, 75, 19, 27, 51, 53], ⟨369, true, (53047/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [65, 74, 76, 20, 7, 6, 39], ⟨679, true, (18619/125000)⟩⟩, ⟨.polynomial 73, [78, 0], ⟨249, true, (374401/500000)⟩⟩]
def state90 : List Endpoint := [⟨249, true, (374401/500000)⟩, ⟨679, true, (18619/125000)⟩, ⟨369, true, (53047/200000)⟩, ⟨367, true, (208553/1000000)⟩, ⟨346, false, (3274/15625)⟩, ⟨36, true, (295143/1000000)⟩, ⟨457, true, (164127/1000000)⟩, ⟨17, true, (15799/125000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 75, [93, 92, 6], ⟨45, true, (350127/1000000)⟩⟩, ⟨.polynomial 76, [94, 8, 51], ⟨14, true, (373943/1000000)⟩⟩, ⟨.polynomial 78, [94, 92, 23], ⟨56, true, (340579/1000000)⟩⟩, ⟨.polynomial 107, [95, 54, 30], ⟨58, true, (232389/500000)⟩⟩, ⟨.polynomial 79, [11, 94, 79], ⟨16, true, (39049/125000)⟩⟩, ⟨.polynomial 123, [93, 52, 27], ⟨245, true, (1201/3125)⟩⟩, ⟨.polynomial 137, [40, 58, 56], ⟨124, true, (177199/250000)⟩⟩, ⟨.polynomial 3, [78, 93, 16], ⟨247, false, (267053/500000)⟩⟩]
def state91 : List Endpoint := [⟨247, false, (267053/500000)⟩, ⟨124, true, (177199/250000)⟩, ⟨245, true, (1201/3125)⟩, ⟨16, true, (39049/125000)⟩, ⟨58, true, (232389/500000)⟩, ⟨56, true, (340579/1000000)⟩, ⟨14, true, (373943/1000000)⟩, ⟨45, true, (350127/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 82, [95, 94, 16], ⟨259, true, (325259/1000000)⟩⟩, ⟨.polynomial 139, [54, 95, 10], ⟨269, true, (455279/1000000)⟩⟩, ⟨.polynomial 83, [22, 96, 51], ⟨289, true, (400739/1000000)⟩⟩, ⟨.polynomial 108, [31, 59, 33], ⟨345, true, (3267/10000)⟩⟩, ⟨.polynomial 84, [32, 15, 91], ⟨347, true, (401911/1000000)⟩⟩, ⟨.polynomial 85, [33, 15, 68], ⟨349, true, (134571/250000)⟩⟩, ⟨.polynomial 131, [96, 17, 89], ⟨136, true, (394553/1000000)⟩⟩, ⟨.polynomial 124, [37, 93, 91], ⟨458, true, (142333/500000)⟩⟩]
def state92 : List Endpoint := [⟨458, true, (142333/500000)⟩, ⟨136, true, (394553/1000000)⟩, ⟨349, true, (134571/250000)⟩, ⟨347, true, (401911/1000000)⟩, ⟨345, true, (3267/10000)⟩, ⟨289, true, (400739/1000000)⟩, ⟨269, true, (455279/1000000)⟩, ⟨259, true, (325259/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 87, [32, 94, 59], ⟨148, true, (519113/1000000)⟩⟩, ⟨.polynomial 89, [106, 17, 53, 59, 87], ⟨234, true, (8017/50000)⟩⟩, ⟨.polynomial 125, [52, 7, 60, 104, 89], ⟨278, true, (50629/250000)⟩⟩, ⟨.polynomial 9, [45, 103, 108, 104, 56], ⟨138, true, (67653/500000)⟩⟩, ⟨.polynomial 90, [109, 6, 56, 104, 57], ⟨389, true, (145441/1000000)⟩⟩, ⟨.polynomial 91, [104, 34, 69, 1, 39], ⟨358, true, (120457/1000000)⟩⟩, ⟨.polynomial 109, [21, 110, 116, 16, 96], ⟨456, true, (9899/100000)⟩⟩, ⟨.polynomial 92, [5, 39, 111, 108, 95], ⟨346, true, (20193/200000)⟩⟩]
def state93 : List Endpoint := [⟨346, true, (20193/200000)⟩, ⟨456, true, (9899/100000)⟩, ⟨358, true, (120457/1000000)⟩, ⟨389, true, (145441/1000000)⟩, ⟨138, true, (67653/500000)⟩, ⟨278, true, (50629/250000)⟩, ⟨234, true, (8017/50000)⟩, ⟨148, true, (519113/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 126, [18, 77, 17, 104, 95], ⟨145, true, (144801/1000000)⟩⟩, ⟨.polynomial 127, [18, 104, 113, 75, 17], ⟨146, true, (18791/125000)⟩⟩, ⟨.polynomial 110, [114, 35, 26, 105, 18], ⟨469, true, (173807/1000000)⟩⟩, ⟨.polynomial 94, [26, 104, 71, 107, 91], ⟨59, true, (38507/250000)⟩⟩, ⟨.polynomial 17, [16, 105, 111, 108, 92], ⟨359, true, (262187/1000000)⟩⟩, ⟨.polynomial 18, [126, 82, 120, 22, 69], ⟨129, true, (6159/50000)⟩⟩, ⟨.polynomial 19, [115, 107, 89, 5, 54], ⟨149, true, (160453/1000000)⟩⟩, ⟨.polynomial 20, [65, 112, 117, 18, 63], ⟨237, true, (48491/250000)⟩⟩]
def state94 : List Endpoint := [⟨237, true, (48491/250000)⟩, ⟨149, true, (160453/1000000)⟩, ⟨129, true, (6159/50000)⟩, ⟨359, true, (262187/1000000)⟩, ⟨59, true, (38507/250000)⟩, ⟨469, true, (173807/1000000)⟩, ⟨146, true, (18791/125000)⟩, ⟨145, true, (144801/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 99, [66, 92, 118, 82, 64], ⟨127, true, (157031/1000000)⟩⟩, ⟨.polynomial 128, [24, 62, 22, 113, 104], ⟨589, true, (207627/1000000)⟩⟩, ⟨.polynomial 133, [110, 83, 47, 126, 12, 124, 53], ⟨78, true, (80723/500000)⟩⟩, ⟨.polynomial 23, [9, 121, 110, 35, 114, 5, 68], ⟨147, true, (31131/200000)⟩⟩, ⟨.polynomial 140, [112, 22, 2, 12, 51, 120, 105], ⟨689, true, (181363/1000000)⟩⟩, ⟨.polynomial 134, [114, 13, 6, 85, 117, 22, 54], ⟨145, true, (72771/500000)⟩⟩, ⟨.polynomial 114, [77, 120, 36, 6, 135, 25, 110], ⟨37, true, (35163/200000)⟩⟩, ⟨.polynomial 29, [115, 124, 52, 1, 17, 13, 105], ⟨356, true, (128739/1000000)⟩⟩]
def state95 : List Endpoint := [⟨356, true, (128739/1000000)⟩, ⟨37, true, (35163/200000)⟩, ⟨145, true, (72771/500000)⟩, ⟨689, true, (181363/1000000)⟩, ⟨147, true, (31131/200000)⟩, ⟨78, true, (80723/500000)⟩, ⟨589, true, (207627/1000000)⟩, ⟨127, true, (157031/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨356, true, (128739/1000000)⟩, ⟨37, true, (35163/200000)⟩, ⟨145, true, (72771/500000)⟩, ⟨689, true, (181363/1000000)⟩, ⟨147, true, (31131/200000)⟩, ⟨78, true, (80723/500000)⟩, ⟨589, true, (207627/1000000)⟩, ⟨127, true, (157031/1000000)⟩, ⟨237, true, (48491/250000)⟩, ⟨149, true, (160453/1000000)⟩, ⟨359, true, (262187/1000000)⟩, ⟨59, true, (38507/250000)⟩, ⟨469, true, (173807/1000000)⟩, ⟨146, true, (18791/125000)⟩, ⟨346, true, (20193/200000)⟩, ⟨456, true, (9899/100000)⟩, ⟨358, true, (120457/1000000)⟩, ⟨389, true, (145441/1000000)⟩, ⟨138, true, (67653/500000)⟩, ⟨278, true, (50629/250000)⟩, ⟨234, true, (8017/50000)⟩, ⟨148, true, (519113/1000000)⟩, ⟨458, true, (142333/500000)⟩, ⟨347, true, (401911/1000000)⟩, ⟨345, true, (3267/10000)⟩, ⟨289, true, (400739/1000000)⟩, ⟨269, true, (455279/1000000)⟩, ⟨259, true, (325259/1000000)⟩, ⟨247, false, (267053/500000)⟩, ⟨245, true, (1201/3125)⟩, ⟨16, true, (39049/125000)⟩, ⟨58, true, (232389/500000)⟩, ⟨56, true, (340579/1000000)⟩, ⟨14, true, (373943/1000000)⟩, ⟨45, true, (350127/1000000)⟩, ⟨249, true, (374401/500000)⟩, ⟨679, true, (18619/125000)⟩, ⟨369, true, (53047/200000)⟩, ⟨367, true, (208553/1000000)⟩, ⟨346, false, (3274/15625)⟩, ⟨36, true, (295143/1000000)⟩, ⟨457, true, (164127/1000000)⟩, ⟨579, true, (139259/1000000)⟩, ⟨479, true, (249389/1000000)⟩, ⟨137, false, (17107/62500)⟩, ⟨368, true, (49089/500000)⟩, ⟨679, false, (117341/500000)⟩, ⟨569, true, (70607/500000)⟩, ⟨369, false, (114347/250000)⟩, ⟨567, true, (154579/1000000)⟩, ⟨236, false, (461167/1000000)⟩, ⟨134, false, (856597/1000000)⟩, ⟨578, true, (8557/40000)⟩, ⟨357, true, (109063/500000)⟩, ⟨479, false, (48021/125000)⟩, ⟨247, true, (399327/1000000)⟩, ⟨239, true, (188619/500000)⟩, ⟨24, true, (475179/1000000)⟩, ⟨248, true, (93971/500000)⟩, ⟨258, true, (274961/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨126, false, (627687/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 55, 57, 61, 63, 65, 67, 68, 72, 74, 76, 79, 82, 86, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 30, [58, 47, 25, 15, 35, 77, 66], ⟨256, true, (195149/1000000)⟩⟩, ⟨.polynomial 31, [58, 78, 90, 32, 96, 60, 69], ⟨26, true, (146533/500000)⟩⟩, ⟨.polynomial 32, [22, 8, 37, 18, 58, 24, 71], ⟨258, true, (279663/1000000)⟩⟩, ⟨.polynomial 33, [92, 55, 83, 0, 58, 80, 71], ⟨267, true, (215391/1000000)⟩⟩, ⟨.polynomial 129, [82, 95, 96, 53, 15, 80, 50], ⟨15, true, (159149/1000000)⟩⟩, ⟨.polynomial 41, [7, 50, 89, 84, 91, 82, 75], ⟨168, true, (277309/1000000)⟩⟩, ⟨.polynomial 42, [47, 51, 59, 85, 29, 83, 76], ⟨678, true, (31799/200000)⟩⟩, ⟨.polynomial 118, [27, 10, 92, 33, 97, 19, 55], ⟨248, true, (2992/15625)⟩⟩]
def state96 : List Endpoint := [⟨248, true, (2992/15625)⟩, ⟨678, true, (31799/200000)⟩, ⟨168, true, (277309/1000000)⟩, ⟨15, true, (159149/1000000)⟩, ⟨267, true, (215391/1000000)⟩, ⟨258, true, (279663/1000000)⟩, ⟨26, true, (146533/500000)⟩, ⟨256, true, (195149/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 119, [65, 69, 41, 95, 106, 51, 81], ⟨79, true, (5141/40000)⟩⟩, ⟨.polynomial 102, [29, 51, 33, 96, 38, 91, 63], ⟨235, true, (230247/1000000)⟩⟩, ⟨.polynomial 120, [31, 92, 28, 53, 95, 71, 61], ⟨789, true, (54123/500000)⟩⟩, ⟨.polynomial 103, [68, 74, 84], ⟨14, false, (162579/250000)⟩⟩, ⟨.polynomial 44, [10, 107, 101], ⟨24, true, (239533/500000)⟩⟩, ⟨.polynomial 45, [53, 108, 27], ⟨34, true, (122277/250000)⟩⟩, ⟨.polynomial 104, [64, 103, 53], ⟨234, false, (577703/1000000)⟩⟩, ⟨.polynomial 50, [23, 102, 97], ⟨239, true, (94991/250000)⟩⟩]
def state97 : List Endpoint := [⟨239, true, (94991/250000)⟩, ⟨234, false, (577703/1000000)⟩, ⟨34, true, (122277/250000)⟩, ⟨24, true, (239533/500000)⟩, ⟨14, false, (162579/250000)⟩, ⟨789, true, (54123/500000)⟩, ⟨235, true, (230247/1000000)⟩, ⟨79, true, (5141/40000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 51, [105, 15, 31], ⟨245, true, (387139/1000000)⟩⟩, ⟨.polynomial 138, [72, 24, 21], ⟨124, true, (712013/1000000)⟩⟩, ⟨.polynomial 52, [107, 14, 98], ⟨247, true, (401391/1000000)⟩⟩, ⟨.polynomial 53, [108, 91, 31], ⟨269, false, (76211/125000)⟩⟩, ⟨.polynomial 105, [1, 92, 107], ⟨479, false, (47763/125000)⟩⟩, ⟨.polynomial 54, [28, 17, 97], ⟨126, true, (232711/500000)⟩⟩, ⟨.polynomial 54, [84, 18, 98], ⟨127, false, (4989/15625)⟩⟩, ⟨.polynomial 130, [19, 110, 59], ⟨269, true, (457343/1000000)⟩⟩]
def state98 : List Endpoint := [⟨269, true, (457343/1000000)⟩, ⟨127, false, (4989/15625)⟩, ⟨126, true, (232711/500000)⟩, ⟨479, false, (47763/125000)⟩, ⟨269, false, (76211/125000)⟩, ⟨247, true, (401391/1000000)⟩, ⟨124, true, (712013/1000000)⟩, ⟨245, true, (387139/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨269, true, (457343/1000000)⟩, ⟨127, false, (4989/15625)⟩, ⟨126, true, (232711/500000)⟩, ⟨479, false, (47763/125000)⟩, ⟨269, false, (76211/125000)⟩, ⟨247, true, (401391/1000000)⟩, ⟨124, true, (712013/1000000)⟩, ⟨245, true, (387139/1000000)⟩, ⟨239, true, (94991/250000)⟩, ⟨234, false, (577703/1000000)⟩, ⟨34, true, (122277/250000)⟩, ⟨24, true, (239533/500000)⟩, ⟨14, false, (162579/250000)⟩, ⟨789, true, (54123/500000)⟩, ⟨235, true, (230247/1000000)⟩, ⟨79, true, (5141/40000)⟩, ⟨248, true, (2992/15625)⟩, ⟨678, true, (31799/200000)⟩, ⟨168, true, (277309/1000000)⟩, ⟨15, true, (159149/1000000)⟩, ⟨267, true, (215391/1000000)⟩, ⟨258, true, (279663/1000000)⟩, ⟨26, true, (146533/500000)⟩, ⟨256, true, (195149/1000000)⟩, ⟨356, true, (128739/1000000)⟩, ⟨37, true, (35163/200000)⟩, ⟨145, true, (72771/500000)⟩, ⟨689, true, (181363/1000000)⟩, ⟨147, true, (31131/200000)⟩, ⟨78, true, (80723/500000)⟩, ⟨127, true, (157031/1000000)⟩, ⟨149, true, (160453/1000000)⟩, ⟨359, true, (262187/1000000)⟩, ⟨469, true, (173807/1000000)⟩, ⟨146, true, (18791/125000)⟩, ⟨346, true, (20193/200000)⟩, ⟨456, true, (9899/100000)⟩, ⟨389, true, (145441/1000000)⟩, ⟨278, true, (50629/250000)⟩, ⟨234, true, (8017/50000)⟩, ⟨259, true, (325259/1000000)⟩, ⟨247, false, (267053/500000)⟩, ⟨16, true, (39049/125000)⟩, ⟨56, true, (340579/1000000)⟩, ⟨45, true, (350127/1000000)⟩, ⟨249, true, (374401/500000)⟩, ⟨679, true, (18619/125000)⟩, ⟨369, true, (53047/200000)⟩, ⟨367, true, (208553/1000000)⟩, ⟨579, true, (139259/1000000)⟩, ⟨479, true, (249389/1000000)⟩, ⟨137, false, (17107/62500)⟩, ⟨569, true, (70607/500000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 39, 41, 43, 44, 51, 52, 54, 56, 58, 59, 60, 61, 62, 66, 67, 68, 71, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 121, [38, 79, 13], ⟨289, true, (201881/500000)⟩⟩, ⟨.polynomial 55, [36, 25, 37], ⟨345, true, (164347/500000)⟩⟩, ⟨.polynomial 56, [37, 50, 74], ⟨347, true, (201259/500000)⟩⟩, ⟨.polynomial 57, [38, 50, 36], ⟨349, true, (540007/1000000)⟩⟩, ⟨.polynomial 58, [76, 75, 21], ⟨478, true, (68999/200000)⟩⟩, ⟨.polynomial 66, [2, 67], ⟨357, true, (10997/50000)⟩⟩, ⟨.polynomial 67, [1, 66], ⟨578, true, (214977/1000000)⟩⟩, ⟨.polynomial 136, [46], ⟨123, true, (8017/50000)⟩⟩]
def state99 : List Endpoint := [⟨123, true, (8017/50000)⟩, ⟨578, true, (214977/1000000)⟩, ⟨357, true, (10997/50000)⟩, ⟨478, true, (68999/200000)⟩, ⟨349, true, (540007/1000000)⟩, ⟨347, true, (201259/500000)⟩, ⟨345, true, (164347/500000)⟩, ⟨289, true, (201881/500000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 69, [34], ⟨134, false, (427229/500000)⟩⟩, ⟨.polynomial 70, [7], ⟨135, false, (335653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, true⟩, [77, 91, 97, 32, 66, 19], ⟨236, false, (28471/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [78, 92, 98, 33, 55, 18], ⟨456, true, (9937/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [78, 86, 27, 37, 55, 36, 64], ⟨567, true, (6221/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [78, 47, 15, 94, 52, 91], ⟨346, true, (6321/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [55, 86, 34, 95, 79, 15], ⟨126, false, (78357/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,5, false⟩, [56, 87, 35, 96, 29, 77, 9], ⟨356, false, (5601/25000)⟩⟩]
def state100 : List Endpoint := [⟨356, false, (5601/25000)⟩, ⟨126, false, (78357/125000)⟩, ⟨346, true, (6321/62500)⟩, ⟨567, true, (6221/40000)⟩, ⟨456, true, (9937/100000)⟩, ⟨236, false, (28471/62500)⟩, ⟨135, false, (335653/500000)⟩, ⟨134, false, (427229/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [57, 88, 36, 97, 8, 7, 67], ⟨136, false, (288319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [58, 89, 37, 98, 25, 78, 91], ⟨369, false, (455703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [59, 90, 38, 99, 24, 46], ⟨146, true, (3777/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,8, true⟩, [60, 91, 39, 100, 35, 14], ⟨468, true, (93413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [61, 92, 40, 101, 60, 93, 69], ⟨569, true, (17687/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [62, 93, 41, 102, 100, 24], ⟨679, false, (46569/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 55, 22, 103, 104, 99, 59], ⟨368, true, (24641/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [87, 73, 102, 28, 39, 22], ⟨278, true, (10261/50000)⟩⟩]
def state101 : List Endpoint := [⟨278, true, (10261/50000)⟩, ⟨368, true, (24641/250000)⟩, ⟨679, false, (46569/200000)⟩, ⟨569, true, (17687/125000)⟩, ⟨468, true, (93413/1000000)⟩, ⟨146, true, (3777/25000)⟩, ⟨369, false, (455703/1000000)⟩, ⟨136, false, (288319/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 74, 103, 29, 106, 101, 61], ⟨378, true, (23403/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 3,1, false⟩, [10, 93, 45, 55, 17, 8], ⟨137, false, (53833/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [11, 94, 46, 56, 71, 57, 59], ⟨479, true, (50217/200000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [12, 95, 47, 57, 67, 97, 6], ⟨579, true, (69803/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [32, 74, 107, 48, 118, 70, 112], ⟨17, true, (25293/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [33, 75, 108, 49, 36, 17, 102], ⟨457, true, (20729/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [90, 99, 10, 18, 40, 119, 118], ⟨36, true, (295881/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,4, true⟩, [91, 100, 11, 19, 93, 108], ⟨346, false, (208519/1000000)⟩⟩]
def state102 : List Endpoint := [⟨346, false, (208519/1000000)⟩, ⟨36, true, (295881/1000000)⟩, ⟨457, true, (20729/125000)⟩, ⟨17, true, (25293/200000)⟩, ⟨579, true, (69803/500000)⟩, ⟨479, true, (50217/200000)⟩, ⟨137, false, (53833/200000)⟩, ⟨378, true, (23403/200000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨346, false, (208519/1000000)⟩, ⟨36, true, (295881/1000000)⟩, ⟨457, true, (20729/125000)⟩, ⟨17, true, (25293/200000)⟩, ⟨579, true, (69803/500000)⟩, ⟨479, true, (50217/200000)⟩, ⟨137, false, (53833/200000)⟩, ⟨378, true, (23403/200000)⟩, ⟨278, true, (10261/50000)⟩, ⟨368, true, (24641/250000)⟩, ⟨679, false, (46569/200000)⟩, ⟨569, true, (17687/125000)⟩, ⟨468, true, (93413/1000000)⟩, ⟨146, true, (3777/25000)⟩, ⟨369, false, (455703/1000000)⟩, ⟨136, false, (288319/500000)⟩, ⟨356, false, (5601/25000)⟩, ⟨346, true, (6321/62500)⟩, ⟨567, true, (6221/40000)⟩, ⟨456, true, (9937/100000)⟩, ⟨236, false, (28471/62500)⟩, ⟨135, false, (335653/500000)⟩, ⟨134, false, (427229/500000)⟩, ⟨123, true, (8017/50000)⟩, ⟨578, true, (214977/1000000)⟩, ⟨357, true, (10997/50000)⟩, ⟨349, true, (540007/1000000)⟩, ⟨347, true, (201259/500000)⟩, ⟨479, false, (47763/125000)⟩, ⟨269, false, (76211/125000)⟩, ⟨247, true, (401391/1000000)⟩, ⟨239, true, (94991/250000)⟩, ⟨234, false, (577703/1000000)⟩, ⟨24, true, (239533/500000)⟩, ⟨14, false, (162579/250000)⟩, ⟨789, true, (54123/500000)⟩, ⟨248, true, (2992/15625)⟩, ⟨678, true, (31799/200000)⟩, ⟨168, true, (277309/1000000)⟩, ⟨15, true, (159149/1000000)⟩, ⟨267, true, (215391/1000000)⟩, ⟨258, true, (279663/1000000)⟩, ⟨256, true, (195149/1000000)⟩, ⟨356, true, (128739/1000000)⟩, ⟨37, true, (35163/200000)⟩, ⟨689, true, (181363/1000000)⟩, ⟨147, true, (31131/200000)⟩, ⟨78, true, (80723/500000)⟩, ⟨127, true, (157031/1000000)⟩, ⟨149, true, (160453/1000000)⟩, ⟨359, true, (262187/1000000)⟩, ⟨469, true, (173807/1000000)⟩, ⟨389, true, (145441/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 35, 36, 37, 40, 41, 43, 44, 45, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 69, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [59, 68, 12, 19, 27, 25, 7], ⟨367, true, (210823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [60, 69, 13, 20, 27, 51, 53], ⟨369, true, (134453/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [61, 70, 14, 21, 7, 6, 37], ⟨679, true, (1503/10000)⟩⟩, ⟨.polynomial 73, [73, 0], ⟨249, true, (15003/20000)⟩⟩, ⟨.polynomial 74, [5, 89, 21], ⟨34, true, (490017/1000000)⟩⟩, ⟨.polynomial 75, [89, 88, 7], ⟨45, true, (43979/125000)⟩⟩, ⟨.polynomial 76, [90, 9, 52], ⟨14, true, (4689/12500)⟩⟩, ⟨.polynomial 78, [90, 88, 25], ⟨56, true, (13661/40000)⟩⟩]
def state103 : List Endpoint := [⟨56, true, (13661/40000)⟩, ⟨14, true, (4689/12500)⟩, ⟨45, true, (43979/125000)⟩, ⟨34, true, (490017/1000000)⟩, ⟨249, true, (15003/20000)⟩, ⟨679, true, (1503/10000)⟩, ⟨369, true, (134453/500000)⟩, ⟨367, true, (210823/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 107, [91, 55, 32], ⟨58, true, (469423/1000000)⟩⟩, ⟨.polynomial 79, [12, 90, 76], ⟨16, true, (62493/200000)⟩⟩, ⟨.polynomial 123, [89, 52, 29], ⟨245, true, (387519/1000000)⟩⟩, ⟨.polynomial 137, [41, 59, 57], ⟨124, true, (714077/1000000)⟩⟩, ⟨.polynomial 3, [75, 89, 17], ⟨247, false, (53241/100000)⟩⟩, ⟨.polynomial 82, [91, 90, 17], ⟨259, true, (162803/500000)⟩⟩, ⟨.polynomial 139, [54, 91, 11], ⟨269, true, (458691/1000000)⟩⟩, ⟨.polynomial 83, [23, 92, 50], ⟨289, true, (203233/500000)⟩⟩]
def state104 : List Endpoint := [⟨289, true, (203233/500000)⟩, ⟨269, true, (458691/1000000)⟩, ⟨259, true, (162803/500000)⟩, ⟨247, false, (53241/100000)⟩, ⟨124, true, (714077/1000000)⟩, ⟨245, true, (387519/1000000)⟩, ⟨16, true, (62493/200000)⟩, ⟨58, true, (469423/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 84, [33, 15, 86], ⟨347, true, (404959/1000000)⟩⟩, ⟨.polynomial 85, [34, 15, 68], ⟨349, true, (543849/1000000)⟩⟩, ⟨.polynomial 131, [91, 17, 85], ⟨136, true, (396823/1000000)⟩⟩, ⟨.polynomial 124, [38, 31, 87], ⟨458, true, (285783/1000000)⟩⟩, ⟨.polynomial 87, [33, 32, 58], ⟨148, true, (260901/500000)⟩⟩, ⟨.polynomial 88, [91, 33, 58], ⟨478, true, (5397/15625)⟩⟩, ⟨.polynomial 141, [34, 73, 67], ⟨489, true, (448583/1000000)⟩⟩, ⟨.polynomial 89, [103, 19, 54, 59, 85], ⟨234, true, (32521/200000)⟩⟩]
def state105 : List Endpoint := [⟨234, true, (32521/200000)⟩, ⟨489, true, (448583/1000000)⟩, ⟨478, true, (5397/15625)⟩, ⟨148, true, (260901/500000)⟩, ⟨458, true, (285783/1000000)⟩, ⟨136, true, (396823/1000000)⟩, ⟨349, true, (543849/1000000)⟩, ⟨347, true, (404959/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 125, [54, 8, 60, 101, 87], ⟨278, true, (206459/1000000)⟩⟩, ⟨.polynomial 142, [113, 100, 20, 105, 57], ⟨38, true, (18771/200000)⟩⟩, ⟨.polynomial 9, [49, 101, 106, 102, 58], ⟨138, true, (137533/1000000)⟩⟩, ⟨.polynomial 90, [107, 9, 58, 102, 59], ⟨389, true, (148717/1000000)⟩⟩, ⟨.polynomial 91, [102, 37, 71, 1, 43], ⟨358, true, (122319/1000000)⟩⟩, ⟨.polynomial 109, [23, 108, 114, 18, 95], ⟨456, true, (99651/1000000)⟩⟩, ⟨.polynomial 92, [6, 43, 109, 106, 94], ⟨346, true, (3177/31250)⟩⟩, ⟨.polynomial 126, [20, 80, 19, 102, 94], ⟨145, true, (73353/500000)⟩⟩]
def state106 : List Endpoint := [⟨145, true, (73353/500000)⟩, ⟨346, true, (3177/31250)⟩, ⟨456, true, (99651/1000000)⟩, ⟨358, true, (122319/1000000)⟩, ⟨389, true, (148717/1000000)⟩, ⟨138, true, (137533/1000000)⟩, ⟨38, true, (18771/200000)⟩, ⟨278, true, (206459/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 127, [20, 102, 111, 78, 19], ⟨146, true, (75961/500000)⟩⟩, ⟨.polynomial 143, [112, 11, 69, 103, 20], ⟨468, true, (93783/1000000)⟩⟩, ⟨.polynomial 110, [113, 39, 30, 104, 21], ⟨469, true, (174893/1000000)⟩⟩, ⟨.polynomial 94, [29, 104, 74, 106, 91], ⟨59, true, (77649/500000)⟩⟩, ⟨.polynomial 18, [123, 85, 118, 24, 70], ⟨129, true, (15633/125000)⟩⟩, ⟨.polynomial 19, [113, 106, 90, 5, 58], ⟨149, true, (8097/50000)⟩⟩, ⟨.polynomial 20, [68, 110, 115, 21, 66], ⟨237, true, (6133/31250)⟩⟩, ⟨.polynomial 99, [69, 93, 116, 85, 67], ⟨127, true, (15877/100000)⟩⟩]
def state107 : List Endpoint := [⟨127, true, (15877/100000)⟩, ⟨237, true, (6133/31250)⟩, ⟨149, true, (8097/50000)⟩, ⟨129, true, (15633/125000)⟩, ⟨59, true, (77649/500000)⟩, ⟨469, true, (174893/1000000)⟩, ⟨468, true, (93783/1000000)⟩, ⟨146, true, (75961/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨127, true, (15877/100000)⟩, ⟨237, true, (6133/31250)⟩, ⟨149, true, (8097/50000)⟩, ⟨129, true, (15633/125000)⟩, ⟨59, true, (77649/500000)⟩, ⟨469, true, (174893/1000000)⟩, ⟨468, true, (93783/1000000)⟩, ⟨146, true, (75961/500000)⟩, ⟨346, true, (3177/31250)⟩, ⟨456, true, (99651/1000000)⟩, ⟨358, true, (122319/1000000)⟩, ⟨389, true, (148717/1000000)⟩, ⟨138, true, (137533/1000000)⟩, ⟨38, true, (18771/200000)⟩, ⟨278, true, (206459/1000000)⟩, ⟨234, true, (32521/200000)⟩, ⟨489, true, (448583/1000000)⟩, ⟨148, true, (260901/500000)⟩, ⟨458, true, (285783/1000000)⟩, ⟨136, true, (396823/1000000)⟩, ⟨349, true, (543849/1000000)⟩, ⟨347, true, (404959/1000000)⟩, ⟨289, true, (203233/500000)⟩, ⟨269, true, (458691/1000000)⟩, ⟨259, true, (162803/500000)⟩, ⟨247, false, (53241/100000)⟩, ⟨16, true, (62493/200000)⟩, ⟨58, true, (469423/1000000)⟩, ⟨56, true, (13661/40000)⟩, ⟨14, true, (4689/12500)⟩, ⟨45, true, (43979/125000)⟩, ⟨249, true, (15003/20000)⟩, ⟨679, true, (1503/10000)⟩, ⟨367, true, (210823/1000000)⟩, ⟨346, false, (208519/1000000)⟩, ⟨36, true, (295881/1000000)⟩, ⟨457, true, (20729/125000)⟩, ⟨579, true, (69803/500000)⟩, ⟨479, true, (50217/200000)⟩, ⟨137, false, (53833/200000)⟩, ⟨368, true, (24641/250000)⟩, ⟨679, false, (46569/200000)⟩, ⟨569, true, (17687/125000)⟩, ⟨369, false, (455703/1000000)⟩, ⟨356, false, (5601/25000)⟩, ⟨567, true, (6221/40000)⟩, ⟨236, false, (28471/62500)⟩, ⟨134, false, (427229/500000)⟩, ⟨578, true, (214977/1000000)⟩, ⟨357, true, (10997/50000)⟩, ⟨269, false, (76211/125000)⟩, ⟨247, true, (401391/1000000)⟩, ⟨239, true, (94991/250000)⟩, ⟨24, true, (239533/500000)⟩, ⟨248, true, (2992/15625)⟩, ⟨258, true, (279663/1000000)⟩, ⟨356, true, (128739/1000000)⟩, ⟨37, true, (35163/200000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨489, false, (43856463827/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 44, 45, 46, 49, 50, 51, 54, 56, 58, 60, 62, 64, 65, 69, 70, 71, 73, 76, 81, 83, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 128, [24, 16, 22, 76, 68], ⟨589, true, (20977/100000)⟩⟩, ⟨.polynomial 133, [74, 58, 41, 89, 11, 87, 45], ⟨78, true, (164671/1000000)⟩⟩, ⟨.polynomial 23, [9, 84, 74, 33, 77, 5, 52], ⟨147, true, (39169/250000)⟩⟩, ⟨.polynomial 140, [76, 23, 2, 11, 45, 83, 69], ⟨689, true, (183317/1000000)⟩⟩, ⟨.polynomial 134, [78, 12, 6, 60, 80, 23, 47], ⟨145, true, (3687/25000)⟩⟩, ⟨.polynomial 114, [58, 83, 34, 6, 97, 26, 74], ⟨37, true, (2778/15625)⟩⟩, ⟨.polynomial 29, [79, 87, 46, 1, 16, 13, 69], ⟨356, true, (64849/500000)⟩⟩, ⟨.polynomial 30, [61, 49, 29, 16, 38, 80, 69], ⟨256, true, (98663/500000)⟩⟩]
def state108 : List Endpoint := [⟨256, true, (98663/500000)⟩, ⟨356, true, (64849/500000)⟩, ⟨37, true, (2778/15625)⟩, ⟨145, true, (3687/25000)⟩, ⟨689, true, (183317/1000000)⟩, ⟨147, true, (39169/250000)⟩, ⟨78, true, (164671/1000000)⟩, ⟨589, true, (20977/100000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 31, [61, 81, 92, 35, 98, 63, 72], ⟨26, true, (148129/500000)⟩⟩, ⟨.polynomial 32, [24, 8, 40, 19, 61, 27, 74], ⟨258, true, (283997/1000000)⟩⟩, ⟨.polynomial 33, [94, 58, 85, 0, 61, 83, 74], ⟨267, true, (54297/250000)⟩⟩, ⟨.polynomial 129, [85, 97, 98, 56, 15, 83, 52], ⟨15, true, (161289/1000000)⟩⟩, ⟨.polynomial 42, [48, 52, 61, 18, 33, 85, 78], ⟨678, true, (160839/1000000)⟩⟩, ⟨.polynomial 118, [28, 9, 93, 36, 98, 18, 56], ⟨248, true, (194713/1000000)⟩⟩, ⟨.polynomial 119, [67, 73, 43, 96, 106, 52, 83], ⟨79, true, (6467/50000)⟩⟩, ⟨.polynomial 120, [32, 92, 27, 53, 95, 74, 62], ⟨789, true, (27433/250000)⟩⟩]
def state109 : List Endpoint := [⟨789, true, (27433/250000)⟩, ⟨79, true, (6467/50000)⟩, ⟨248, true, (194713/1000000)⟩, ⟨678, true, (160839/1000000)⟩, ⟨15, true, (161289/1000000)⟩, ⟨267, true, (54297/250000)⟩, ⟨258, true, (283997/1000000)⟩, ⟨26, true, (148129/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 103, [69, 76, 85], ⟨14, false, (646429/1000000)⟩⟩, ⟨.polynomial 44, [8, 107, 101], ⟨24, true, (241129/500000)⟩⟩, ⟨.polynomial 45, [53, 108, 26], ⟨34, true, (98109/200000)⟩⟩, ⟨.polynomial 104, [65, 103, 53], ⟨234, false, (114211/200000)⟩⟩, ⟨.polynomial 50, [21, 102, 97], ⟨239, true, (23891/62500)⟩⟩, ⟨.polynomial 51, [105, 13, 30], ⟨245, true, (389977/1000000)⟩⟩, ⟨.polynomial 138, [73, 22, 19], ⟨124, true, (716837/1000000)⟩⟩, ⟨.polynomial 52, [107, 12, 98], ⟨247, true, (100797/250000)⟩⟩]
def state110 : List Endpoint := [⟨247, true, (100797/250000)⟩, ⟨124, true, (716837/1000000)⟩, ⟨245, true, (389977/1000000)⟩, ⟨239, true, (23891/62500)⟩, ⟨234, false, (114211/200000)⟩, ⟨34, true, (98109/200000)⟩, ⟨24, true, (241129/500000)⟩, ⟨14, false, (646429/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨247, true, (100797/250000)⟩, ⟨124, true, (716837/1000000)⟩, ⟨245, true, (389977/1000000)⟩, ⟨239, true, (23891/62500)⟩, ⟨234, false, (114211/200000)⟩, ⟨34, true, (98109/200000)⟩, ⟨24, true, (241129/500000)⟩, ⟨14, false, (646429/1000000)⟩, ⟨789, true, (27433/250000)⟩, ⟨79, true, (6467/50000)⟩, ⟨248, true, (194713/1000000)⟩, ⟨678, true, (160839/1000000)⟩, ⟨15, true, (161289/1000000)⟩, ⟨267, true, (54297/250000)⟩, ⟨258, true, (283997/1000000)⟩, ⟨26, true, (148129/500000)⟩, ⟨256, true, (98663/500000)⟩, ⟨356, true, (64849/500000)⟩, ⟨37, true, (2778/15625)⟩, ⟨145, true, (3687/25000)⟩, ⟨689, true, (183317/1000000)⟩, ⟨147, true, (39169/250000)⟩, ⟨78, true, (164671/1000000)⟩, ⟨127, true, (15877/100000)⟩, ⟨149, true, (8097/50000)⟩, ⟨469, true, (174893/1000000)⟩, ⟨468, true, (93783/1000000)⟩, ⟨146, true, (75961/500000)⟩, ⟨346, true, (3177/31250)⟩, ⟨456, true, (99651/1000000)⟩, ⟨389, true, (148717/1000000)⟩, ⟨38, true, (18771/200000)⟩, ⟨278, true, (206459/1000000)⟩, ⟨234, true, (32521/200000)⟩, ⟨259, true, (162803/500000)⟩, ⟨247, false, (53241/100000)⟩, ⟨16, true, (62493/200000)⟩, ⟨56, true, (13661/40000)⟩, ⟨45, true, (43979/125000)⟩, ⟨249, true, (15003/20000)⟩, ⟨679, true, (1503/10000)⟩, ⟨367, true, (210823/1000000)⟩, ⟨579, true, (69803/500000)⟩, ⟨479, true, (50217/200000)⟩, ⟨137, false, (53833/200000)⟩, ⟨569, true, (17687/125000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (12873641487/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 31, 32, 33, 35, 37, 38, 39, 48, 49, 50, 52, 54, 55, 56, 57, 61, 62, 63, 66, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 53, [70, 54, 25], ⟨269, false, (304301/500000)⟩⟩, ⟨.polynomial 105, [1, 55, 69], ⟨479, false, (380307/1000000)⟩⟩, ⟨.polynomial 54, [25, 15, 60], ⟨126, true, (234479/500000)⟩⟩, ⟨.polynomial 130, [16, 71, 43], ⟨269, true, (57561/125000)⟩⟩, ⟨.polynomial 121, [36, 72, 12], ⟨289, true, (409191/1000000)⟩⟩, ⟨.polynomial 55, [33, 22, 34], ⟨345, true, (331013/1000000)⟩⟩, ⟨.polynomial 56, [34, 47, 67], ⟨347, true, (405487/1000000)⟩⟩, ⟨.polynomial 58, [68, 33, 18], ⟨478, true, (173811/500000)⟩⟩]
def state111 : List Endpoint := [⟨478, true, (173811/500000)⟩, ⟨347, true, (405487/1000000)⟩, ⟨345, true, (331013/1000000)⟩, ⟨289, true, (409191/1000000)⟩, ⟨269, true, (57561/125000)⟩, ⟨126, true, (234479/500000)⟩, ⟨479, false, (380307/1000000)⟩, ⟨269, false, (304301/500000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 66, [1, 60], ⟨357, true, (221563/1000000)⟩⟩, ⟨.polynomial 67, [1, 59], ⟨578, true, (108307/500000)⟩⟩, ⟨.polynomial 136, [43], ⟨123, true, (32521/200000)⟩⟩, ⟨.polynomial 69, [30], ⟨134, false, (21313/25000)⟩⟩, ⟨.polynomial 70, [6], ⟨135, false, (668987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [70, 83, 89, 28, 51, 15], ⟨456, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,6, true⟩, [70, 77, 23, 32, 51, 31, 59], ⟨567, true, (78183/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [70, 42, 12, 85, 48, 82], ⟨346, true, (5091/50000)⟩⟩]
def state112 : List Endpoint := [⟨346, true, (5091/50000)⟩, ⟨567, true, (78183/500000)⟩, ⟨456, true, (49991/500000)⟩, ⟨135, false, (668987/1000000)⟩, ⟨134, false, (21313/25000)⟩, ⟨123, true, (32521/200000)⟩, ⟨578, true, (108307/500000)⟩, ⟨357, true, (221563/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [71, 37, 39, 16, 71], ⟨127, false, (316631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, false⟩, [52, 78, 30, 87, 72, 0], ⟨126, false, (125119/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,1, false⟩, [53, 79, 31, 88, 7, 6, 62], ⟨136, false, (286651/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [54, 80, 32, 89, 22, 70, 82], ⟨369, false, (3633/8000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [55, 81, 33, 90, 21, 41], ⟨146, true, (76291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,8, true⟩, [56, 82, 34, 91, 31, 13], ⟨468, true, (94733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [57, 83, 35, 92, 56, 84, 64], ⟨569, true, (35443/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [58, 84, 36, 93, 91, 21], ⟨679, false, (289/1250)⟩⟩]
def state113 : List Endpoint := [⟨679, false, (289/1250)⟩, ⟨569, true, (35443/250000)⟩, ⟨468, true, (94733/1000000)⟩, ⟨146, true, (76291/500000)⟩, ⟨369, false, (3633/8000)⟩, ⟨136, false, (286651/500000)⟩, ⟨126, false, (125119/200000)⟩, ⟨127, false, (316631/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 49, 20, 94, 95, 90, 54], ⟨368, true, (98911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,8, false⟩, [79, 68, 93, 25, 35, 20], ⟨278, true, (26111/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 69, 94, 26, 97, 92, 56], ⟨378, true, (118629/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 4,9, false⟩, [9, 85, 40, 50, 66, 51, 52], ⟨479, true, (252669/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,1), 7, 5,9, false⟩, [10, 86, 41, 51, 62, 88, 5], ⟨579, true, (34989/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 0,1, true⟩, [28, 69, 97, 42, 107, 65, 102], ⟨17, true, (15817/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [29, 70, 98, 43, 32, 16, 92], ⟨457, true, (10463/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [81, 90, 9, 17, 36, 108, 62], ⟨36, true, (298183/1000000)⟩⟩]
def state114 : List Endpoint := [⟨36, true, (298183/1000000)⟩, ⟨457, true, (10463/62500)⟩, ⟨17, true, (15817/125000)⟩, ⟨579, true, (34989/250000)⟩, ⟨479, true, (252669/1000000)⟩, ⟨378, true, (118629/1000000)⟩, ⟨278, true, (26111/125000)⟩, ⟨368, true, (98911/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨36, true, (298183/1000000)⟩, ⟨457, true, (10463/62500)⟩, ⟨17, true, (15817/125000)⟩, ⟨579, true, (34989/250000)⟩, ⟨479, true, (252669/1000000)⟩, ⟨378, true, (118629/1000000)⟩, ⟨278, true, (26111/125000)⟩, ⟨368, true, (98911/1000000)⟩, ⟨679, false, (289/1250)⟩, ⟨468, true, (94733/1000000)⟩, ⟨146, true, (76291/500000)⟩, ⟨369, false, (3633/8000)⟩, ⟨136, false, (286651/500000)⟩, ⟨346, true, (5091/50000)⟩, ⟨567, true, (78183/500000)⟩, ⟨456, true, (49991/500000)⟩, ⟨135, false, (668987/1000000)⟩, ⟨123, true, (32521/200000)⟩, ⟨578, true, (108307/500000)⟩, ⟨357, true, (221563/1000000)⟩, ⟨347, true, (405487/1000000)⟩, ⟨479, false, (380307/1000000)⟩, ⟨269, false, (304301/500000)⟩, ⟨247, true, (100797/250000)⟩, ⟨239, true, (23891/62500)⟩, ⟨234, false, (114211/200000)⟩, ⟨24, true, (241129/500000)⟩, ⟨14, false, (646429/1000000)⟩, ⟨789, true, (27433/250000)⟩, ⟨248, true, (194713/1000000)⟩, ⟨678, true, (160839/1000000)⟩, ⟨15, true, (161289/1000000)⟩, ⟨258, true, (283997/1000000)⟩, ⟨256, true, (98663/500000)⟩, ⟨356, true, (64849/500000)⟩, ⟨689, true, (183317/1000000)⟩, ⟨147, true, (39169/250000)⟩, ⟨78, true, (164671/1000000)⟩, ⟨127, true, (15877/100000)⟩, ⟨149, true, (8097/50000)⟩, ⟨469, true, (174893/1000000)⟩, ⟨139, true, (301077/1000000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (26799/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 25, 30, 31, 32, 35, 36, 38, 39, 40, 42, 43, 44, 46, 48, 49, 52, 53, 54, 55, 56, 57, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [45, 53, 9, 15, 20, 19, 5], ⟨367, true, (106559/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [46, 54, 10, 16, 5, 4, 29], ⟨679, true, (75819/500000)⟩⟩, ⟨.polynomial 73, [57, 0], ⟨249, true, (11742/15625)⟩⟩, ⟨.polynomial 74, [3, 73, 16], ⟨34, true, (493003/1000000)⟩⟩, ⟨.polynomial 75, [73, 72, 5], ⟨45, true, (5522/15625)⟩⟩, ⟨.polynomial 76, [74, 7, 41], ⟨14, true, (94053/250000)⟩⟩, ⟨.polynomial 107, [74, 43, 24], ⟨58, true, (94857/200000)⟩⟩, ⟨.polynomial 79, [9, 73, 59], ⟨16, true, (39067/125000)⟩⟩]
def state115 : List Endpoint := [⟨16, true, (39067/125000)⟩, ⟨58, true, (94857/200000)⟩, ⟨14, true, (94053/250000)⟩, ⟨45, true, (5522/15625)⟩, ⟨34, true, (493003/1000000)⟩, ⟨249, true, (11742/15625)⟩, ⟨679, true, (75819/500000)⟩, ⟨367, true, (106559/500000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 123, [72, 41, 23], ⟨245, true, (97577/250000)⟩⟩, ⟨.polynomial 137, [32, 47, 45], ⟨124, true, (359317/500000)⟩⟩, ⟨.polynomial 3, [59, 72, 14], ⟨247, false, (265413/500000)⟩⟩, ⟨.polynomial 82, [74, 73, 14], ⟨259, true, (81489/250000)⟩⟩, ⟨.polynomial 83, [18, 74, 40], ⟨289, true, (20581/50000)⟩⟩, ⟨.polynomial 84, [26, 12, 68], ⟨347, true, (203969/500000)⟩⟩, ⟨.polynomial 131, [72, 13, 66], ⟨136, true, (199559/500000)⟩⟩, ⟨.polynomial 124, [30, 24, 68], ⟨458, true, (57543/200000)⟩⟩]
def state116 : List Endpoint := [⟨458, true, (57543/200000)⟩, ⟨136, true, (199559/500000)⟩, ⟨347, true, (203969/500000)⟩, ⟨289, true, (20581/50000)⟩, ⟨259, true, (81489/250000)⟩, ⟨247, false, (265413/500000)⟩, ⟨124, true, (359317/500000)⟩, ⟨245, true, (97577/250000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 88, [71, 25, 46], ⟨478, true, (87143/250000)⟩⟩, ⟨.polynomial 141, [26, 57, 52], ⟨489, true, (452943/1000000)⟩⟩, ⟨.polynomial 89, [83, 15, 42, 47, 66], ⟨234, true, (82327/500000)⟩⟩, ⟨.polynomial 9, [36, 79, 84, 80, 44], ⟨138, true, (139503/1000000)⟩⟩, ⟨.polynomial 91, [79, 27, 54, 0, 32], ⟨358, true, (124031/1000000)⟩⟩, ⟨.polynomial 109, [16, 85, 91, 12, 72], ⟨456, true, (100239/1000000)⟩⟩, ⟨.polynomial 92, [3, 32, 86, 83, 72], ⟨346, true, (102299/1000000)⟩⟩, ⟨.polynomial 126, [14, 62, 13, 79, 72], ⟨145, true, (148363/1000000)⟩⟩]
def state117 : List Endpoint := [⟨145, true, (148363/1000000)⟩, ⟨346, true, (102299/1000000)⟩, ⟨456, true, (100239/1000000)⟩, ⟨358, true, (124031/1000000)⟩, ⟨138, true, (139503/1000000)⟩, ⟨234, true, (82327/500000)⟩, ⟨489, true, (452943/1000000)⟩, ⟨478, true, (87143/250000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 127, [14, 79, 88, 60, 13], ⟨146, true, (153353/1000000)⟩⟩, ⟨.polynomial 143, [89, 8, 54, 80, 14], ⟨468, true, (47591/500000)⟩⟩, ⟨.polynomial 94, [21, 80, 57, 82, 69], ⟨59, true, (156427/1000000)⟩⟩, ⟨.polynomial 18, [99, 66, 94, 17, 54], ⟨129, true, (25337/200000)⟩⟩, ⟨.polynomial 19, [89, 82, 69, 4, 44], ⟨149, true, (163247/1000000)⟩⟩, ⟨.polynomial 20, [52, 86, 91, 15, 50], ⟨237, true, (12397/62500)⟩⟩, ⟨.polynomial 99, [53, 72, 92, 66, 51], ⟨127, true, (160313/1000000)⟩⟩, ⟨.polynomial 128, [19, 13, 18, 87, 80], ⟨589, true, (212117/1000000)⟩⟩]
def state118 : List Endpoint := [⟨589, true, (212117/1000000)⟩, ⟨127, true, (160313/1000000)⟩, ⟨237, true, (12397/62500)⟩, ⟨149, true, (163247/1000000)⟩, ⟨129, true, (25337/200000)⟩, ⟨59, true, (156427/1000000)⟩, ⟨468, true, (47591/500000)⟩, ⟨146, true, (153353/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨589, true, (212117/1000000)⟩, ⟨127, true, (160313/1000000)⟩, ⟨237, true, (12397/62500)⟩, ⟨149, true, (163247/1000000)⟩, ⟨129, true, (25337/200000)⟩, ⟨59, true, (156427/1000000)⟩, ⟨468, true, (47591/500000)⟩, ⟨146, true, (153353/1000000)⟩, ⟨346, true, (102299/1000000)⟩, ⟨456, true, (100239/1000000)⟩, ⟨358, true, (124031/1000000)⟩, ⟨234, true, (82327/500000)⟩, ⟨458, true, (57543/200000)⟩, ⟨136, true, (199559/500000)⟩, ⟨347, true, (203969/500000)⟩, ⟨247, false, (265413/500000)⟩, ⟨16, true, (39067/125000)⟩, ⟨58, true, (94857/200000)⟩, ⟨14, true, (94053/250000)⟩, ⟨45, true, (5522/15625)⟩, ⟨34, true, (493003/1000000)⟩, ⟨249, true, (11742/15625)⟩, ⟨367, true, (106559/500000)⟩, ⟨457, true, (10463/62500)⟩, ⟨17, true, (15817/125000)⟩, ⟨479, true, (252669/1000000)⟩, ⟨368, true, (98911/1000000)⟩, ⟨679, false, (289/1250)⟩, ⟨369, false, (3633/8000)⟩, ⟨567, true, (78183/500000)⟩, ⟨578, true, (108307/500000)⟩, ⟨357, true, (221563/1000000)⟩, ⟨269, false, (304301/500000)⟩, ⟨247, true, (100797/250000)⟩, ⟨239, true, (23891/62500)⟩, ⟨24, true, (241129/500000)⟩, ⟨258, true, (283997/1000000)⟩, ⟨356, true, (64849/500000)⟩, ⟨179, true, (115077/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (96769357/251000000)⟩, ⟨349, false, (2600526981/3150050000)⟩, ⟨345, false, (23201/50000)⟩, ⟨124, false, (220/251)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (26799/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 16, 17, 18, 21, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 39, 40, 43, 46, 50, 51, 54, 55, 56, 58, 64, 66, 74, 75, 76, 77, 78, 79, 82, 84, 85, 86, 87, 88, 89, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 23, [7, 53, 45, 21, 48, 4, 32], ⟨147, true, (78813/500000)⟩⟩, ⟨.polynomial 134, [48, 9, 4, 38, 50, 14, 29], ⟨145, true, (37327/250000)⟩⟩, ⟨.polynomial 29, [48, 54, 28, 0, 12, 9, 42], ⟨356, true, (130587/1000000)⟩⟩, ⟨.polynomial 31, [38, 49, 57, 20, 62, 39, 44], ⟨26, true, (149623/500000)⟩⟩, ⟨.polynomial 32, [15, 4, 25, 14, 38, 16, 46], ⟨258, true, (288431/1000000)⟩⟩, ⟨.polynomial 33, [59, 35, 53, 0, 38, 51, 46], ⟨267, true, (109543/500000)⟩⟩, ⟨.polynomial 129, [53, 62, 63, 35, 11, 51, 33], ⟨15, true, (163229/1000000)⟩⟩, ⟨.polynomial 38, [27, 53, 26, 33, 67, 13, 50], ⟨68, true, (71021/250000)⟩⟩]
def state119 : List Endpoint := [⟨68, true, (71021/250000)⟩, ⟨15, true, (163229/1000000)⟩, ⟨267, true, (109543/500000)⟩, ⟨258, true, (288431/1000000)⟩, ⟨26, true, (149623/500000)⟩, ⟨356, true, (130587/1000000)⟩, ⟨145, true, (37327/250000)⟩, ⟨147, true, (78813/500000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 42, [31, 34, 39, 14, 22, 54, 51], ⟨678, true, (40723/250000)⟩⟩, ⟨.polynomial 119, [44, 47, 27, 62, 70, 34, 53], ⟨79, true, (130043/1000000)⟩⟩, ⟨.polynomial 44, [6, 69, 64], ⟨24, true, (242623/500000)⟩⟩, ⟨.polynomial 46, [69, 35, 10], ⟨14, true, (188581/500000)⟩⟩, ⟨.polynomial 47, [71, 4, 18], ⟨48, true, (236133/500000)⟩⟩, ⟨.polynomial 48, [71, 3, 38], ⟨49, true, (7433/15625)⟩⟩, ⟨.polynomial 50, [16, 67, 64], ⟨239, true, (12011/31250)⟩⟩, ⟨.polynomial 138, [48, 16, 14], ⟨124, true, (721127/1000000)⟩⟩]
def state120 : List Endpoint := [⟨124, true, (721127/1000000)⟩, ⟨239, true, (12011/31250)⟩, ⟨49, true, (7433/15625)⟩, ⟨48, true, (236133/500000)⟩, ⟨14, true, (188581/500000)⟩, ⟨24, true, (242623/500000)⟩, ⟨79, true, (130043/1000000)⟩, ⟨678, true, (40723/250000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨124, true, (721127/1000000)⟩, ⟨239, true, (12011/31250)⟩, ⟨49, true, (7433/15625)⟩, ⟨48, true, (236133/500000)⟩, ⟨14, true, (188581/500000)⟩, ⟨24, true, (242623/500000)⟩, ⟨678, true, (40723/250000)⟩, ⟨68, true, (71021/250000)⟩, ⟨15, true, (163229/1000000)⟩, ⟨267, true, (109543/500000)⟩, ⟨356, true, (130587/1000000)⟩, ⟨147, true, (78813/500000)⟩, ⟨468, true, (47591/500000)⟩, ⟨346, true, (102299/1000000)⟩, ⟨456, true, (100239/1000000)⟩, ⟨247, false, (265413/500000)⟩, ⟨16, true, (39067/125000)⟩, ⟨249, true, (11742/15625)⟩, ⟨367, true, (106559/500000)⟩, ⟨145, false, (153/500)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 15, 22, 24, 25, 31, 32, 37, 38, 55, 61, 62, 63, 64, 67, 68, 70, 71, 73, 74, 75, 78] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 52, [26, 9, 23], ⟨247, true, (202543/500000)⟩⟩, ⟨.polynomial 55, [14, 11, 15], ⟨345, true, (533/1600)⟩⟩, ⟨.polynomial 56, [15, 20, 25], ⟨347, true, (408417/1000000)⟩⟩, ⟨.polynomial 144, [17, 15, 24], ⟨458, true, (288421/1000000)⟩⟩, ⟨.polynomial 58, [27, 16, 10], ⟨478, true, (175537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, false⟩, [20, 28, 14, 31, 5, 16], ⟨146, true, (38489/250000)⟩⟩]
def state121 : List Endpoint := [⟨146, true, (38489/250000)⟩, ⟨478, true, (175537/500000)⟩, ⟨458, true, (288421/1000000)⟩, ⟨347, true, (408417/1000000)⟩, ⟨345, true, (533/1600)⟩, ⟨247, true, (202543/500000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-236133/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-188581/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-12011/31250),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-11742/15625),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-721127/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((1067/1600),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((711579/1000000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-39067/125000),[])]
def factor10 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-175537/500000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-408417/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-38489/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-78813/500000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-71021/250000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-130587/1000000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-202543/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,6,4,5) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[7]), (1,[3, 6]), (-1,[0, 6])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,8,4,5) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [((551/1000),[]), (-1,[2]), (-1,[3, 4]), (-1,[11]), (1,[2, 11]), (1,[3, 10])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (5,1,0,6,4) true (160757041/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((-130157041/100000000),[4, 7]), ((130157041/100000000),[3, 4]), ((-153/500),[7]), ((130157041/100000000),[6]), ((-130157041/100000000),[]), ((153/500),[3, 6]), ((160757041/100000000),[5]), ((-160757041/100000000),[5, 6])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-242623/500000),[])]
def factor34 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-7433/15625),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (236133/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((236133/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (188581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((188581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (12011/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((12011/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (11742/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((11742/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (721127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((721127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (533/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((533/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (288421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((288421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (39067/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((39067/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (175537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((175537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (408417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((408417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (38489/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((38489/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (78813/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((78813/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (71021/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((71021/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (130587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((130587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (202543/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((202543/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,6,4,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 1 0 6 4 true (101/250) (559/1000) (3049/10000) (160757041/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,1,0) true (101/250) (163229/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨15, true, (163229/1000000)⟩) (by decide +kernel)))
      (square_floor hs (1,0,6) true (559/1000) (39067/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨16, true, (39067/125000)⟩) (by decide +kernel)))
      (square_floor hs (0,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨46, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,5,6)) :=
      Bracket.read_sound (b := (4,5,6)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,5,6)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨24, true, (242623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((242623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (7433/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((7433/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((343733/1000000),(440557/1000000)), ((99579/500000),(311733/1000000)), ((681823/1000000),(397199/500000)), ((631357/1000000),(332473/500000)), ((595771/1000000),(659343/1000000)), ((756259/1000000),(207059/250000)), ((697537/1000000),(220/251)), ((407589/1000000),(129329/200000)), ((43301/200000),(466619/1000000)), ((327689/1000000),(695387/1000000)), ((224111/250000),1), ((156239/1000000),(4817/25000)), ((191949/1000000),(281999/1000000)), ((466193/500000),1)]

def box0 : Box := [((31/251),(499333/1000000)), ((31/251),(492143/1000000)), ((26799/50000),(220/251)), ((595771/1000000),(220/251)), ((26799/50000),(220/251)), ((570567/1000000),(220/251)), ((314469/500000),(220/251)), ((74769/250000),(2293/3125)), ((43301/200000),(629483/1000000)), ((305799/1000000),(730243/1000000)), ((707469/1000000),1), ((31/251),(404229/1000000)), ((31/251),(333329/1000000)), ((52719/62500),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(595771/1000000)⟩, ⟨0,11,false,(404229/1000000)⟩, ⟨1,0,false,(499333/1000000)⟩, ⟨2,1,false,(492143/1000000)⟩, ⟨3,12,false,(333329/1000000)⟩, ⟨3,13,true,(52719/62500)⟩, ⟨4,5,true,(570567/1000000)⟩, ⟨5,10,true,(707469/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmppmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(471661/1000000)), ((31/251),(492143/1000000)), ((26799/50000),(220/251)), ((595771/1000000),(220/251)), ((26799/50000),(332473/500000)), ((570567/1000000),(207059/250000)), ((314469/500000),(220/251)), ((74769/250000),(2293/3125)), ((43301/200000),(256713/500000)), ((305799/1000000),(139759/200000)), ((707469/1000000),1), ((31/251),(166393/500000)), ((31/251),(333329/1000000)), ((52719/62500),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(755687/1000000)⟩, ⟨7,4,false,(332473/500000)⟩, ⟨7,11,false,(166393/500000)⟩, ⟨8,5,false,(207059/250000)⟩, ⟨9,0,false,(471661/1000000)⟩, ⟨10,8,false,(533759/1000000)⟩, ⟨11,8,false,(256713/500000)⟩, ⟨12,9,false,(139759/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(471661/1000000)), ((31/251),(492143/1000000)), ((26799/50000),(220/251)), ((595771/1000000),(220/251)), ((26799/50000),(332473/500000)), ((570567/1000000),(207059/250000)), ((697537/1000000),(220/251)), ((407589/1000000),(358289/500000)), ((43301/200000),(466619/1000000)), ((321923/1000000),(695387/1000000)), ((707469/1000000),1), ((31/251),(166393/500000)), ((31/251),(333329/1000000)), ((52719/62500),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(358289/500000)⟩, ⟨14,9,false,(695387/1000000)⟩, ⟨15,7,true,(407589/1000000)⟩, ⟨16,9,true,(318753/1000000)⟩, ⟨17,6,true,(666567/1000000)⟩, ⟨18,6,true,(697537/1000000)⟩, ⟨19,8,false,(466619/1000000)⟩, ⟨19,9,true,(321923/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(440557/1000000)), ((26393/200000),(492143/1000000)), ((26799/50000),(173607/200000)), ((595771/1000000),(332473/500000)), ((595771/1000000),(332473/500000)), ((595771/1000000),(207059/250000)), ((697537/1000000),(220/251)), ((407589/1000000),(358289/500000)), ((43301/200000),(466619/1000000)), ((321923/1000000),(695387/1000000)), ((707469/1000000),1), ((31/251),(166393/500000)), ((26393/200000),(333329/1000000)), ((52719/62500),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(207059/250000)⟩, ⟨20,5,true,(595771/1000000)⟩, ⟨21,0,false,(440557/1000000)⟩, ⟨22,2,false,(173607/200000)⟩, ⟨23,12,true,(26393/200000)⟩, ⟨24,1,true,(26393/200000)⟩, ⟨25,3,false,(332473/500000)⟩, ⟨25,4,true,(595771/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((343733/1000000),(440557/1000000)), ((26393/200000),(440557/1000000)), ((595771/1000000),(397199/500000)), ((595771/1000000),(332473/500000)), ((595771/1000000),(332473/500000)), ((595771/1000000),(207059/250000)), ((697537/1000000),(220/251)), ((407589/1000000),(129329/200000)), ((43301/200000),(466619/1000000)), ((327689/1000000),(695387/1000000)), ((707469/1000000),1), ((31/251),(166393/500000)), ((26393/200000),(333329/1000000)), ((52719/62500),1)]
def cutGroup4 : List Cut := [⟨26,1,false,(440557/1000000)⟩, ⟨27,9,true,(327689/1000000)⟩, ⟨28,7,false,(140599/200000)⟩, ⟨29,2,false,(397199/500000)⟩, ⟨30,2,true,(595771/1000000)⟩, ⟨31,7,false,(129329/200000)⟩, ⟨32,0,true,(140391/1000000)⟩, ⟨33,0,true,(343733/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((343733/1000000),(440557/1000000)), ((99579/500000),(311733/1000000)), ((681823/1000000),(397199/500000)), ((595771/1000000),(332473/500000)), ((595771/1000000),(332473/500000)), ((144179/200000),(207059/250000)), ((697537/1000000),(220/251)), ((407589/1000000),(129329/200000)), ((43301/200000),(466619/1000000)), ((327689/1000000),(695387/1000000)), ((707469/1000000),1), ((156239/1000000),(4817/25000)), ((191949/1000000),(333329/1000000)), ((170541/200000),1)]
def cutGroup5 : List Cut := [⟨33,1,true,(99579/500000)⟩, ⟨0,11,false,(4817/25000)⟩, ⟨34,13,true,(170541/200000)⟩, ⟨1,5,true,(144179/200000)⟩, ⟨35,12,true,(191949/1000000)⟩, ⟨36,1,false,(311733/1000000)⟩, ⟨36,2,true,(681823/1000000)⟩, ⟨36,11,true,(156239/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨3,12,false,(281999/1000000)⟩, ⟨3,13,true,(466193/500000)⟩, ⟨4,5,true,(367549/500000)⟩, ⟨5,10,true,(224111/250000)⟩, ⟨6,4,false,(659343/1000000)⟩, ⟨37,3,true,(631357/1000000)⟩, ⟨37,5,true,(756259/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state121, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor7.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor7 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  exact coordinate_false p hbox hs hstate121


end Stage0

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
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmppmpmm.bounds_hold p hc  hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS
  exact Stage0.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBEP hBFP hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmppmpmmm
