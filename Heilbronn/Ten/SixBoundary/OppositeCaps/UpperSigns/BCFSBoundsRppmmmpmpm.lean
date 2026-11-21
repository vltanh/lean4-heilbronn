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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmp

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4664863107167/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((528591139251/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((32783505001/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 1 7 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((31472861053/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3567146150993/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4576143921079/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb14
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht14⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41123541586767/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb15 := (Bracket.fact (5,2,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  exact ht15

def seeds : List Endpoint := [⟨138, false, (16449523217989/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41123541586767/62750000000000)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (4198567743/6300100000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (16449523217989/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16449523217989/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41123541586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41123541586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (4198567743/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((4198567743/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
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
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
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
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 45, 25], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [6, 45, 25], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [4, 34, 26], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [69, 60, 66, 65, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [70, 58, 68, 64, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [67, 56, 65, 61, 16], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [72, 41, 2, 56, 21], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 7, [73, 41, 69, 54, 16], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 44, 55, 45, 8], ⟨234, true, (28431/250000)⟩⟩, ⟨.polynomial 9, [0, 33, 53, 46, 14], ⟨347, true, (14561/62500)⟩⟩, ⟨.polynomial 10, [72, 51, 65, 60, 26], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [74, 34, 64, 57, 24], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [5, 36, 58, 44, 14], ⟨127, true, (46461/200000)⟩⟩, ⟨.polynomial 13, [58, 34, 55, 38, 12], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [75, 38, 73, 46, 11], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [7, 42, 69, 51, 27], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨127, true, (46461/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (14561/62500)⟩, ⟨234, true, (28431/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 36, 4, 42, 19], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [41, 83, 49, 82, 7, 80, 19], ⟨27, true, (123397/1000000)⟩⟩, ⟨.polynomial 18, [55, 58, 42, 67, 50, 63, 15], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [65, 50, 43, 68, 63, 52, 17], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 20, [76, 50, 71, 9, 74, 51, 34], ⟨568, true, (77041/500000)⟩⟩, ⟨.polynomial 21, [71, 45, 62, 58, 69, 50, 26], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [6, 74, 76, 53, 14, 41, 37], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [69, 40, 6, 63, 11, 45, 27], ⟨167, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (47159/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (77041/500000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (123397/1000000)⟩, ⟨149, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 0, 53, 55, 61, 43, 25], ⟨467, true, (100031/1000000)⟩⟩, ⟨.polynomial 25, [19, 77, 56], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 26, [85, 11, 50], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [72, 69, 13], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [33, 73, 9], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 29, [34, 16, 53], ⟨247, false, (55119/100000)⟩⟩, ⟨.polynomial 30, [75, 70, 5], ⟨247, true, (286031/1000000)⟩⟩, ⟨.polynomial 31, [73, 70, 10], ⟨258, true, (170041/500000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (170041/500000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (55119/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (100031/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [34, 22, 56], ⟨137, false, (550519/1000000)⟩⟩, ⟨.polynomial 33, [66, 64, 9], ⟨137, true, (140159/500000)⟩⟩, ⟨.polynomial 34, [58, 9, 10], ⟨146, true, (287349/1000000)⟩⟩, ⟨.polynomial 35, [83, 2], ⟨123, true, (64429/500000)⟩⟩, ⟨.polynomial 36, [84, 6], ⟨234, true, (5147/40000)⟩⟩, ⟨.polynomial 37, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 38, [73], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [55, 80, 94, 21, 105, 54], ⟨37, false, (627687/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (5147/40000)⟩, ⟨123, true, (64429/500000)⟩, ⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨137, false, (550519/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [56, 81, 95, 22, 35, 51], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [57, 82, 96, 23, 95, 9], ⟨578, true, (8711/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 20, 97, 16, 100, 78, 69], ⟨478, true, (123251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 74, 95, 37, 101, 79, 0], ⟨468, true, (125533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 75, 96, 38, 98, 28, 2], ⟨568, true, (192917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [56, 0, 96, 101, 107, 37], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 23, 97, 98, 112, 94, 93], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [54, 78, 87, 0, 19, 85, 75], ⟨456, true, (32171/250000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (32171/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨568, true, (192917/1000000)⟩, ⟨468, true, (125533/1000000)⟩, ⟨478, true, (123251/1000000)⟩, ⟨578, true, (8711/62500)⟩, ⟨78, false, (626307/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨456, true, (32171/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨568, true, (192917/1000000)⟩, ⟨468, true, (125533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (5147/40000)⟩, ⟨123, true, (64429/500000)⟩, ⟨146, true, (287349/1000000)⟩, ⟨137, true, (140159/500000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨247, false, (55119/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨467, true, (100031/1000000)⟩, ⟨167, true, (47159/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨127, true, (46461/200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41123541586767/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 24, 26, 28, 31, 32, 33, 35, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 72, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 99, 100, 101, 102, 103, 104, 107, 110, 111, 114] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [28, 0, 54, 56, 26, 42], ⟨469, false, (307267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [28, 42, 23, 12, 32, 30], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [29, 43, 24, 13, 29], ⟨127, false, (62183/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [30, 44, 25, 14, 10, 53], ⟨347, true, (240129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [31, 45, 26, 15, 12, 28], ⟨137, false, (483791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [32, 46, 27, 16, 60, 24], ⟨479, true, (4221/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [18, 21, 58, 62, 73, 20, 27], ⟨16, true, (127711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [31, 16, 54, 25, 12, 13], ⟨456, false, (273533/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, false, (273533/1000000)⟩, ⟨16, true, (127711/1000000)⟩, ⟨479, true, (4221/40000)⟩, ⟨137, false, (483791/1000000)⟩, ⟨347, true, (240129/1000000)⟩, ⟨127, false, (62183/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (307267/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [32, 49, 18, 4, 15, 35], ⟨247, false, (122381/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 50, 19, 5, 17, 66], ⟨127, true, (377/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [34, 51, 20, 6, 15, 16], ⟨457, false, (26017/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 52, 21, 7, 59, 56], ⟨157, true, (22627/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 28, 58, 59, 60, 29], ⟨356, true, (40203/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 29, 28, 54, 55, 53, 51], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 51, 8, 29, 28, 7, 75], ⟨17, true, (128601/1000000)⟩⟩, ⟨.polynomial 39, [17, 75, 61], ⟨37, true, (18161/62500)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (18161/62500)⟩, ⟨17, true, (128601/1000000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (40203/250000)⟩, ⟨157, true, (22627/200000)⟩, ⟨457, false, (26017/125000)⟩, ⟨127, true, (377/1600)⟩, ⟨247, false, (122381/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [81, 1, 57], ⟨14, true, (314601/1000000)⟩⟩, ⟨.polynomial 41, [18, 71, 4], ⟨235, true, (374431/1000000)⟩⟩, ⟨.polynomial 42, [19, 70, 64], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 43, [75, 73, 19], ⟨245, true, (78671/250000)⟩⟩, ⟨.polynomial 44, [73, 10, 8], ⟨125, true, (2761/6250)⟩⟩, ⟨.polynomial 45, [36, 15, 58], ⟨469, true, (74639/250000)⟩⟩, ⟨.polynomial 46, [61, 8, 59], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 7, [91, 43, 89, 81, 53], ⟨38, true, (97783/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (97783/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨469, true, (74639/250000)⟩, ⟨125, true, (2761/6250)⟩, ⟨245, true, (78671/250000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (374431/1000000)⟩, ⟨14, true, (314601/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [91, 43, 85, 81, 58], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 47, [81, 12, 79, 43, 17], ⟨236, true, (121487/1000000)⟩⟩, ⟨.polynomial 48, [82, 29, 80, 30, 18], ⟨268, true, (108271/1000000)⟩⟩, ⟨.polynomial 49, [83, 4, 81, 5, 19], ⟨269, true, (41277/200000)⟩⟩, ⟨.polynomial 50, [93, 81, 91, 39, 17], ⟨27, true, (169359/1000000)⟩⟩, ⟨.polynomial 15, [5, 72, 91, 78, 62], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [85, 70, 5, 72, 55], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 51, [78, 84, 77, 10, 41, 85, 61], ⟨167, true, (25167/250000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (25167/250000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨27, true, (169359/1000000)⟩, ⟨269, true, (41277/200000)⟩, ⟨268, true, (108271/1000000)⟩, ⟨236, true, (121487/1000000)⟩, ⟨129, true, (97783/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (25167/250000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨27, true, (169359/1000000)⟩, ⟨269, true, (41277/200000)⟩, ⟨268, true, (108271/1000000)⟩, ⟨236, true, (121487/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨245, true, (78671/250000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (374431/1000000)⟩, ⟨14, true, (314601/1000000)⟩, ⟨37, true, (18161/62500)⟩, ⟨579, true, (122469/1000000)⟩, ⟨127, true, (377/1600)⟩, ⟨247, false, (122381/250000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨479, true, (4221/40000)⟩, ⟨137, false, (483791/1000000)⟩, ⟨127, false, (62183/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨36, true, (1634/15625)⟩, ⟨568, true, (192917/1000000)⟩, ⟨247, true, (286031/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 18, 22, 23, 24, 26, 27, 29, 30, 34, 35, 43, 55, 56, 57, 58, 59, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 19, [55, 44, 39, 6, 24, 45, 20], ⟨346, true, (102963/500000)⟩⟩, ⟨.polynomial 21, [12, 40, 52, 49, 11, 44, 30], ⟨357, true, (15657/100000)⟩⟩, ⟨.polynomial 22, [4, 60, 62, 46, 9, 39, 36], ⟨678, true, (94387/1000000)⟩⟩, ⟨.polynomial 24, [52, 3, 46, 47, 51, 40, 28], ⟨467, true, (50463/500000)⟩⟩, ⟨.polynomial 52, [13, 40, 56, 22, 58, 18, 21], ⟨279, true, (46127/250000)⟩⟩, ⟨.polynomial 53, [8, 66, 56], ⟨25, true, (355359/1000000)⟩⟩, ⟨.polynomial 54, [40, 67, 4], ⟨37, false, (25077/40000)⟩⟩, ⟨.polynomial 55, [13, 57, 51], ⟨237, true, (307487/1000000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (307487/1000000)⟩, ⟨37, false, (25077/40000)⟩, ⟨25, true, (355359/1000000)⟩, ⟨279, true, (46127/250000)⟩, ⟨467, true, (50463/500000)⟩, ⟨678, true, (94387/1000000)⟩, ⟨357, true, (15657/100000)⟩, ⟨346, true, (102963/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [62, 58, 4], ⟨247, true, (143463/500000)⟩⟩, ⟨.polynomial 31, [61, 14, 32], ⟨258, true, (98547/250000)⟩⟩, ⟨.polynomial 33, [55, 54, 10], ⟨137, true, (71667/250000)⟩⟩, ⟨.polynomial 56, [7, 29, 47], ⟨469, true, (299451/1000000)⟩⟩, ⟨.polynomial 35, [4, 31], ⟨123, true, (20259/125000)⟩⟩, ⟨.polynomial 36, [5, 29], ⟨234, true, (40087/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [49, 65, 75, 17, 74, 4], ⟨578, true, (36667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 13, 76, 28, 22, 46], ⟨78, false, (616549/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, false, (616549/1000000)⟩, ⟨578, true, (36667/250000)⟩, ⟨234, true, (40087/250000)⟩, ⟨123, true, (20259/125000)⟩, ⟨469, true, (299451/1000000)⟩, ⟨137, true, (71667/250000)⟩, ⟨258, true, (98547/250000)⟩, ⟨247, true, (143463/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [9, 60, 74, 38, 76, 18, 1], ⟨568, true, (194387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [48, 0, 74, 79, 81, 24], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 15, 75, 76, 84, 10, 74], ⟨236, true, (125353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [40, 63, 69, 0, 28, 68, 61], ⟨456, true, (66377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [49, 59, 35, 11, 49], ⟨127, false, (496569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [50, 60, 36, 12, 7, 69], ⟨347, true, (244199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [51, 61, 37, 13, 9, 48], ⟨137, false, (119843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 62, 38, 14, 76, 24], ⟨479, true, (105649/1000000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (105649/1000000)⟩, ⟨137, false, (119843/250000)⟩, ⟨347, true, (244199/1000000)⟩, ⟨127, false, (496569/1000000)⟩, ⟨456, true, (66377/500000)⟩, ⟨236, true, (125353/1000000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (194387/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 12, 28, 78, 53, 25], ⟨146, false, (566733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 1, 20, 16, 90, 37, 84], ⟨17, true, (2182/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [52, 65, 15, 4, 12, 55], ⟨247, false, (479813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 66, 16, 5, 14, 82], ⟨127, true, (244177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 67, 17, 6, 74, 71], ⟨157, true, (11403/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 0, 18, 27, 95, 23, 94], ⟨27, true, (178807/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 30, 74, 75, 76, 28], ⟨356, true, (165013/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 31, 27, 70, 71, 69, 39], ⟨579, true, (64179/500000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (64179/500000)⟩, ⟨356, true, (165013/1000000)⟩, ⟨27, true, (178807/1000000)⟩, ⟨157, true, (11403/100000)⟩, ⟨127, true, (244177/1000000)⟩, ⟨247, false, (479813/1000000)⟩, ⟨17, true, (2182/15625)⟩, ⟨146, false, (566733/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (64179/500000)⟩, ⟨356, true, (165013/1000000)⟩, ⟨27, true, (178807/1000000)⟩, ⟨157, true, (11403/100000)⟩, ⟨127, true, (244177/1000000)⟩, ⟨247, false, (479813/1000000)⟩, ⟨17, true, (2182/15625)⟩, ⟨146, false, (566733/1000000)⟩, ⟨479, true, (105649/1000000)⟩, ⟨137, false, (119843/250000)⟩, ⟨127, false, (496569/1000000)⟩, ⟨456, true, (66377/500000)⟩, ⟨36, true, (52381/500000)⟩, ⟨137, true, (71667/250000)⟩, ⟨247, true, (143463/500000)⟩, ⟨467, true, (50463/500000)⟩, ⟨346, true, (102963/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 21, 23, 28, 31, 33, 34, 49, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 57, [2, 56, 46], ⟨25, true, (364807/1000000)⟩⟩, ⟨.polynomial 39, [13, 54, 40], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 40, [59, 8, 36], ⟨14, true, (20353/62500)⟩⟩, ⟨.polynomial 43, [52, 50, 14], ⟨245, true, (159377/500000)⟩⟩, ⟨.polynomial 44, [50, 8, 7], ⟨125, true, (451207/1000000)⟩⟩, ⟨.polynomial 45, [20, 13, 36], ⟨469, true, (11983/40000)⟩⟩, ⟨.polynomial 46, [38, 6, 37], ⟨569, true, (157179/500000)⟩⟩, ⟨.polynomial 7, [67, 25, 65, 58, 33], ⟨38, true, (1528/15625)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (1528/15625)⟩, ⟨569, true, (157179/500000)⟩, ⟨469, true, (11983/40000)⟩, ⟨125, true, (451207/1000000)⟩, ⟨245, true, (159377/500000)⟩, ⟨14, true, (20353/62500)⟩, ⟨37, true, (145381/500000)⟩, ⟨25, true, (364807/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [67, 25, 62, 58, 37], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 47, [58, 10, 56, 25, 28], ⟨236, true, (126117/1000000)⟩⟩, ⟨.polynomial 49, [59, 3, 57, 4, 29], ⟨269, true, (104367/500000)⟩⟩, ⟨.polynomial 15, [3, 47, 66, 53, 39], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [60, 45, 3, 47, 35], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 58, [25, 59, 52, 12, 11, 60, 39], ⟨67, true, (46953/500000)⟩⟩, ⟨.polynomial 51, [54, 60, 53, 9, 27, 61, 40], ⟨167, true, (102619/1000000)⟩⟩, ⟨.polynomial 19, [65, 54, 49, 5, 29, 55, 25], ⟨346, true, (51833/250000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (51833/250000)⟩, ⟨167, true, (102619/1000000)⟩, ⟨67, true, (46953/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨358, true, (1528/15625)⟩, ⟨269, true, (104367/500000)⟩, ⟨236, true, (126117/1000000)⟩, ⟨129, true, (1528/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 59, [17, 50, 48, 59, 55, 54, 23], ⟨357, true, (161229/1000000)⟩⟩, ⟨.polynomial 22, [5, 3, 72, 56, 9, 49, 47], ⟨678, true, (94489/1000000)⟩⟩, ⟨.polynomial 24, [62, 3, 56, 57, 61, 50, 39], ⟨467, true, (101201/1000000)⟩⟩, ⟨.polynomial 52, [15, 50, 66, 27, 68, 19, 38], ⟨279, true, (5873/31250)⟩⟩, ⟨.polynomial 25, [32, 6, 59], ⟨37, true, (72917/250000)⟩⟩, ⟨.polynomial 55, [11, 66, 60], ⟨237, true, (312117/1000000)⟩⟩, ⟨.polynomial 30, [71, 67, 3], ⟨247, true, (287201/1000000)⟩⟩, ⟨.polynomial 33, [63, 62, 8], ⟨137, true, (288619/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (288619/1000000)⟩, ⟨247, true, (287201/1000000)⟩, ⟨237, true, (312117/1000000)⟩, ⟨37, true, (72917/250000)⟩, ⟨279, true, (5873/31250)⟩, ⟨467, true, (101201/1000000)⟩, ⟨678, true, (94489/1000000)⟩, ⟨357, true, (161229/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [5, 32, 55], ⟨469, true, (5997/20000)⟩⟩, ⟨.polynomial 35, [3, 34], ⟨123, true, (8293/50000)⟩⟩, ⟨.polynomial 36, [4, 31], ⟨234, true, (82863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 10, 83, 6, 19, 54], ⟨78, false, (611889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 10, 80, 14, 88, 6, 79], ⟨236, true, (126303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [49, 68, 74, 0, 25, 73, 66], ⟨456, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 64, 34, 7, 55], ⟨127, false, (248147/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 65, 35, 8, 4, 74], ⟨347, true, (244987/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (244987/1000000)⟩, ⟨127, false, (248147/500000)⟩, ⟨456, true, (33349/250000)⟩, ⟨236, true, (126303/1000000)⟩, ⟨78, false, (611889/1000000)⟩, ⟨234, true, (82863/500000)⟩, ⟨123, true, (8293/50000)⟩, ⟨469, true, (5997/20000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (244987/1000000)⟩, ⟨127, false, (248147/500000)⟩, ⟨456, true, (33349/250000)⟩, ⟨234, true, (82863/500000)⟩, ⟨123, true, (8293/50000)⟩, ⟨469, true, (5997/20000)⟩, ⟨137, true, (288619/1000000)⟩, ⟨247, true, (287201/1000000)⟩, ⟨279, true, (5873/31250)⟩, ⟨467, true, (101201/1000000)⟩, ⟨357, true, (161229/1000000)⟩, ⟨346, true, (51833/250000)⟩, ⟨167, true, (102619/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨269, true, (104367/500000)⟩, ⟨569, true, (157179/500000)⟩, ⟨14, true, (20353/62500)⟩, ⟨127, true, (244177/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 19, 21, 25, 29, 36, 51, 52, 53, 54, 56, 57, 58, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 86, 87, 89, 91] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [23, 28, 17, 7, 4, 21], ⟨137, false, (95739/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [24, 29, 18, 8, 41, 14], ⟨479, true, (1321/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 7, 16, 43, 25, 15], ⟨146, false, (17637/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [25, 1, 11, 10, 49, 19, 46], ⟨17, true, (142883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [25, 32, 10, 4, 7, 27], ⟨247, false, (477291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [26, 33, 11, 5, 9, 47], ⟨127, true, (61531/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 34, 12, 6, 40, 37], ⟨157, true, (22861/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 19, 39, 40, 41, 17], ⟨356, true, (20769/125000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (20769/125000)⟩, ⟨157, true, (22861/200000)⟩, ⟨127, true, (61531/250000)⟩, ⟨247, false, (477291/1000000)⟩, ⟨17, true, (142883/1000000)⟩, ⟨146, false, (17637/31250)⟩, ⟨479, true, (1321/12500)⟩, ⟨137, false, (95739/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 20, 17, 36, 37, 35, 23], ⟨579, true, (5179/40000)⟩⟩, ⟨.polynomial 40, [54, 5, 37], ⟨14, true, (328883/1000000)⟩⟩, ⟨.polynomial 43, [51, 49, 12], ⟨245, true, (79849/250000)⟩⟩, ⟨.polynomial 44, [49, 5, 4], ⟨125, true, (453429/1000000)⟩⟩, ⟨.polynomial 45, [21, 10, 37], ⟨469, true, (299881/1000000)⟩⟩, ⟨.polynomial 46, [39, 4, 38], ⟨569, true, (12619/40000)⟩⟩, ⟨.polynomial 47, [55, 6, 53, 25, 32], ⟨236, true, (63491/500000)⟩⟩, ⟨.polynomial 49, [56, 1, 54, 2, 33], ⟨269, true, (104609/500000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (104609/500000)⟩, ⟨236, true, (63491/500000)⟩, ⟨569, true, (12619/40000)⟩, ⟨469, true, (299881/1000000)⟩, ⟨125, true, (453429/1000000)⟩, ⟨245, true, (79849/250000)⟩, ⟨14, true, (328883/1000000)⟩, ⟨579, true, (5179/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [49, 54, 48, 4, 22, 55, 40], ⟨167, true, (20627/200000)⟩⟩, ⟨.polynomial 19, [59, 49, 45, 2, 24, 50, 18], ⟨346, true, (207661/1000000)⟩⟩, ⟨.polynomial 59, [10, 46, 44, 53, 50, 49, 15], ⟨357, true, (20261/125000)⟩⟩, ⟨.polynomial 24, [55, 2, 50, 51, 54, 45, 39], ⟨467, true, (101273/1000000)⟩⟩, ⟨.polynomial 52, [9, 45, 59, 18, 61, 11, 38], ⟨279, true, (2946/15625)⟩⟩, ⟨.polynomial 55, [6, 58, 53], ⟨237, true, (156491/500000)⟩⟩, ⟨.polynomial 30, [63, 59, 2], ⟨247, true, (287273/1000000)⟩⟩, ⟨.polynomial 33, [56, 55, 6], ⟨137, true, (57827/200000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (57827/200000)⟩, ⟨247, true, (287273/1000000)⟩, ⟨237, true, (156491/500000)⟩, ⟨279, true, (2946/15625)⟩, ⟨467, true, (101273/1000000)⟩, ⟨357, true, (20261/125000)⟩, ⟨346, true, (207661/1000000)⟩, ⟨167, true, (20627/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [4, 22, 49], ⟨469, true, (299953/1000000)⟩⟩, ⟨.polynomial 36, [3, 20], ⟨234, true, (166957/1000000)⟩⟩, ⟨.polynomial 60, [0], ⟨123, true, (166957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [46, 59, 64, 12, 16, 63, 57], ⟨456, true, (133497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [51, 56, 22, 5, 51], ⟨127, false, (248111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [52, 57, 23, 6, 3, 64], ⟨347, true, (9807/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 58, 24, 7, 3, 51], ⟨137, false, (478507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 59, 25, 8, 71, 44], ⟨479, true, (13211/125000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (13211/125000)⟩, ⟨137, false, (478507/1000000)⟩, ⟨347, true, (9807/40000)⟩, ⟨127, false, (248111/500000)⟩, ⟨456, true, (133497/1000000)⟩, ⟨123, true, (166957/1000000)⟩, ⟨234, true, (166957/1000000)⟩, ⟨469, true, (299953/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [54, 7, 16, 73, 55, 45], ⟨146, false, (5639/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 1, 12, 10, 79, 23, 76], ⟨17, true, (143741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [55, 62, 10, 4, 8, 57], ⟨247, false, (95329/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 63, 11, 5, 8, 77], ⟨127, true, (246649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 64, 12, 6, 70, 67], ⟨157, true, (57189/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 20, 69, 70, 71, 18], ⟨356, true, (10399/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 21, 18, 66, 67, 65, 24], ⟨579, true, (129691/1000000)⟩⟩, ⟨.polynomial 40, [84, 5, 67], ⟨14, true, (329741/1000000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (329741/1000000)⟩, ⟨579, true, (129691/1000000)⟩, ⟨356, true, (10399/62500)⟩, ⟨157, true, (57189/500000)⟩, ⟨127, true, (246649/1000000)⟩, ⟨247, false, (95329/200000)⟩, ⟨17, true, (143741/1000000)⟩, ⟨146, false, (5639/10000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (329741/1000000)⟩, ⟨579, true, (129691/1000000)⟩, ⟨356, true, (10399/62500)⟩, ⟨157, true, (57189/500000)⟩, ⟨127, true, (246649/1000000)⟩, ⟨247, false, (95329/200000)⟩, ⟨146, false, (5639/10000)⟩, ⟨479, true, (13211/125000)⟩, ⟨127, false, (248111/500000)⟩, ⟨456, true, (133497/1000000)⟩, ⟨137, true, (57827/200000)⟩, ⟨247, true, (287273/1000000)⟩, ⟨467, true, (101273/1000000)⟩, ⟨346, true, (207661/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 16, 17, 20, 22, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [38, 36, 9], ⟨245, true, (319497/1000000)⟩⟩, ⟨.polynomial 44, [36, 5, 4], ⟨125, true, (454027/1000000)⟩⟩, ⟨.polynomial 45, [14, 9, 24], ⟨469, true, (299961/1000000)⟩⟩, ⟨.polynomial 46, [26, 4, 25], ⟨569, true, (315691/1000000)⟩⟩, ⟨.polynomial 47, [42, 6, 40, 17, 19], ⟨236, true, (127173/1000000)⟩⟩, ⟨.polynomial 49, [43, 1, 41, 2, 20], ⟨269, true, (104659/500000)⟩⟩, ⟨.polynomial 51, [36, 41, 35, 4, 16, 42, 27], ⟨167, true, (12909/125000)⟩⟩, ⟨.polynomial 19, [46, 36, 32, 2, 18, 37, 15], ⟨346, true, (10387/50000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (10387/50000)⟩, ⟨167, true, (12909/125000)⟩, ⟨269, true, (104659/500000)⟩, ⟨236, true, (127173/1000000)⟩, ⟨569, true, (315691/1000000)⟩, ⟨469, true, (299961/1000000)⟩, ⟨125, true, (454027/1000000)⟩, ⟨245, true, (319497/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 59, [10, 33, 31, 40, 37, 36, 14], ⟨357, true, (32453/200000)⟩⟩, ⟨.polynomial 24, [42, 2, 37, 38, 41, 32, 26], ⟨467, true, (101293/1000000)⟩⟩, ⟨.polynomial 52, [9, 32, 46, 17, 48, 11, 25], ⟨279, true, (37731/200000)⟩⟩, ⟨.polynomial 55, [6, 45, 40], ⟨237, true, (313173/1000000)⟩⟩, ⟨.polynomial 30, [50, 46, 2], ⟨247, true, (287293/1000000)⟩⟩, ⟨.polynomial 33, [43, 42, 6], ⟨137, true, (36159/125000)⟩⟩, ⟨.polynomial 56, [4, 21, 36], ⟨469, true, (299981/1000000)⟩⟩, ⟨.polynomial 36, [3, 20], ⟨234, true, (20907/125000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (20907/125000)⟩, ⟨469, true, (299981/1000000)⟩, ⟨137, true, (36159/125000)⟩, ⟨247, true, (287293/1000000)⟩, ⟨237, true, (313173/1000000)⟩, ⟨279, true, (37731/200000)⟩, ⟨467, true, (101293/1000000)⟩, ⟨357, true, (32453/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 60, [0], ⟨123, true, (20907/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [33, 46, 51, 12, 16, 50, 44], ⟨456, true, (133513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [38, 43, 22, 5, 38], ⟨127, false, (248101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [39, 44, 23, 6, 3, 51], ⟨347, true, (122611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [40, 45, 24, 7, 3, 38], ⟨137, false, (95691/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [41, 46, 25, 8, 58, 35], ⟨479, true, (10569/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [41, 7, 16, 60, 42, 36], ⟨146, false, (2819/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 1, 12, 10, 66, 23, 63], ⟨17, true, (28791/200000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (28791/200000)⟩, ⟨146, false, (2819/5000)⟩, ⟨479, true, (10569/100000)⟩, ⟨137, false, (95691/200000)⟩, ⟨347, true, (122611/500000)⟩, ⟨127, false, (248101/500000)⟩, ⟨456, true, (133513/1000000)⟩, ⟨123, true, (20907/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [42, 49, 10, 4, 8, 44], ⟨247, false, (119119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [43, 50, 11, 5, 8, 64], ⟨127, true, (246789/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 51, 12, 6, 57, 54], ⟨157, true, (114397/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 20, 56, 57, 58, 18], ⟨356, true, (166437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 21, 18, 53, 54, 52, 24], ⟨579, true, (129733/1000000)⟩⟩, ⟨.polynomial 40, [71, 5, 54], ⟨14, true, (65991/200000)⟩⟩, ⟨.polynomial 43, [68, 66, 12], ⟨245, true, (319513/1000000)⟩⟩, ⟨.polynomial 44, [66, 5, 4], ⟨125, true, (227093/500000)⟩⟩]
def state26 : List Endpoint := [⟨125, true, (227093/500000)⟩, ⟨245, true, (319513/1000000)⟩, ⟨14, true, (65991/200000)⟩, ⟨579, true, (129733/1000000)⟩, ⟨356, true, (166437/1000000)⟩, ⟨157, true, (114397/1000000)⟩, ⟨127, true, (246789/1000000)⟩, ⟨247, false, (119119/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨125, true, (227093/500000)⟩, ⟨245, true, (319513/1000000)⟩, ⟨14, true, (65991/200000)⟩, ⟨579, true, (129733/1000000)⟩, ⟨356, true, (166437/1000000)⟩, ⟨127, true, (246789/1000000)⟩, ⟨247, false, (119119/250000)⟩, ⟨146, false, (2819/5000)⟩, ⟨479, true, (10569/100000)⟩, ⟨127, false, (248101/500000)⟩, ⟨137, true, (36159/125000)⟩, ⟨247, true, (287293/1000000)⟩, ⟨467, true, (101293/1000000)⟩, ⟨346, true, (10387/50000)⟩, ⟨149, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 9, 10, 13, 18, 19, 22, 24, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [12, 8, 22], ⟨469, true, (299983/1000000)⟩⟩, ⟨.polynomial 46, [24, 4, 23], ⟨569, true, (315733/1000000)⟩⟩, ⟨.polynomial 47, [40, 6, 38, 15, 17], ⟨236, true, (63609/500000)⟩⟩, ⟨.polynomial 49, [41, 1, 39, 2, 18], ⟨269, true, (10467/50000)⟩⟩, ⟨.polynomial 51, [34, 39, 33, 4, 14, 40, 25], ⟨167, true, (103309/1000000)⟩⟩, ⟨.polynomial 19, [44, 34, 30, 2, 16, 35, 14], ⟨346, true, (207761/1000000)⟩⟩, ⟨.polynomial 59, [10, 31, 29, 38, 35, 34, 13], ⟨357, true, (162303/1000000)⟩⟩, ⟨.polynomial 24, [40, 2, 35, 36, 39, 30, 24], ⟨467, true, (50649/500000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (50649/500000)⟩, ⟨357, true, (162303/1000000)⟩, ⟨346, true, (207761/1000000)⟩, ⟨167, true, (103309/1000000)⟩, ⟨269, true, (10467/50000)⟩, ⟨236, true, (63609/500000)⟩, ⟨569, true, (315733/1000000)⟩, ⟨469, true, (299983/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [9, 30, 44, 16, 46, 11, 23], ⟨279, true, (7547/40000)⟩⟩, ⟨.polynomial 55, [6, 43, 38], ⟨237, true, (156609/500000)⟩⟩, ⟨.polynomial 30, [48, 44, 2], ⟨247, true, (143649/500000)⟩⟩, ⟨.polynomial 33, [41, 40, 6], ⟨137, true, (289309/1000000)⟩⟩, ⟨.polynomial 56, [4, 20, 34], ⟨469, true, (74997/250000)⟩⟩, ⟨.polynomial 36, [3, 19], ⟨234, true, (41833/250000)⟩⟩, ⟨.polynomial 60, [0], ⟨123, true, (41833/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [31, 44, 49, 12, 16, 48, 42], ⟨456, true, (26703/200000)⟩⟩]
def state28 : List Endpoint := [⟨456, true, (26703/200000)⟩, ⟨123, true, (41833/250000)⟩, ⟨234, true, (41833/250000)⟩, ⟨469, true, (74997/250000)⟩, ⟨137, true, (289309/1000000)⟩, ⟨247, true, (143649/500000)⟩, ⟨237, true, (156609/500000)⟩, ⟨279, true, (7547/40000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [36, 41, 21, 5, 36], ⟨127, false, (496197/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [37, 42, 22, 6, 3, 49], ⟨347, true, (122617/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [38, 43, 23, 7, 3, 36], ⟨137, false, (239221/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [38, 6, 15, 57, 39, 33], ⟨146, false, (281889/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 28, 11, 9, 63, 22, 60], ⟨17, true, (144007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [39, 46, 9, 3, 7, 41], ⟨247, false, (476431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 47, 10, 4, 7, 61], ⟨127, true, (123413/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 48, 11, 5, 54, 51], ⟨157, true, (57201/500000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (57201/500000)⟩, ⟨127, true, (123413/500000)⟩, ⟨247, false, (476431/1000000)⟩, ⟨17, true, (144007/1000000)⟩, ⟨146, false, (281889/500000)⟩, ⟨137, false, (239221/500000)⟩, ⟨347, true, (122617/500000)⟩, ⟨127, false, (496197/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 19, 53, 54, 55, 17], ⟨356, true, (10403/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 20, 17, 50, 51, 49, 23], ⟨579, true, (129741/1000000)⟩⟩, ⟨.polynomial 40, [68, 5, 51], ⟨14, true, (330007/1000000)⟩⟩, ⟨.polynomial 43, [65, 63, 11], ⟨245, true, (63903/200000)⟩⟩, ⟨.polynomial 44, [63, 5, 4], ⟨125, true, (113557/250000)⟩⟩, ⟨.polynomial 46, [52, 3, 51], ⟨569, true, (315741/1000000)⟩⟩, ⟨.polynomial 47, [68, 5, 66, 24, 45], ⟨236, true, (127229/1000000)⟩⟩, ⟨.polynomial 49, [69, 1, 67, 18, 46], ⟨269, true, (41869/200000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (41869/200000)⟩, ⟨236, true, (127229/1000000)⟩, ⟨569, true, (315741/1000000)⟩, ⟨125, true, (113557/250000)⟩, ⟨245, true, (63903/200000)⟩, ⟨14, true, (330007/1000000)⟩, ⟨579, true, (129741/1000000)⟩, ⟨356, true, (10403/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [62, 67, 61, 3, 20, 68, 53], ⟨167, true, (51659/500000)⟩⟩, ⟨.polynomial 19, [72, 62, 58, 2, 22, 63, 16], ⟨346, true, (103883/500000)⟩⟩, ⟨.polynomial 59, [9, 59, 57, 66, 63, 62, 14], ⟨357, true, (162311/1000000)⟩⟩, ⟨.polynomial 24, [68, 2, 63, 64, 67, 58, 52], ⟨467, true, (101299/1000000)⟩⟩, ⟨.polynomial 52, [8, 58, 72, 44, 74, 10, 51], ⟨279, true, (188679/1000000)⟩⟩, ⟨.polynomial 55, [6, 71, 66], ⟨237, true, (313229/1000000)⟩⟩, ⟨.polynomial 30, [76, 72, 2], ⟨247, true, (287299/1000000)⟩⟩, ⟨.polynomial 33, [69, 68, 6], ⟨137, true, (144659/500000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (144659/500000)⟩, ⟨247, true, (287299/1000000)⟩, ⟨237, true, (313229/1000000)⟩, ⟨279, true, (188679/1000000)⟩, ⟨467, true, (101299/1000000)⟩, ⟨357, true, (162311/1000000)⟩, ⟨346, true, (103883/500000)⟩, ⟨167, true, (51659/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨137, true, (144659/500000)⟩, ⟨247, true, (287299/1000000)⟩, ⟨237, true, (313229/1000000)⟩, ⟨279, true, (188679/1000000)⟩, ⟨467, true, (101299/1000000)⟩, ⟨357, true, (162311/1000000)⟩, ⟨346, true, (103883/500000)⟩, ⟨167, true, (51659/500000)⟩, ⟨269, true, (41869/200000)⟩, ⟨236, true, (127229/1000000)⟩, ⟨569, true, (315741/1000000)⟩, ⟨245, true, (63903/200000)⟩, ⟨14, true, (330007/1000000)⟩, ⟨127, true, (123413/500000)⟩, ⟨247, false, (476431/1000000)⟩, ⟨479, true, (10569/100000)⟩, ⟨149, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 48, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [4, 15, 23], ⟨469, true, (299989/1000000)⟩⟩, ⟨.polynomial 36, [3, 15], ⟨234, true, (20919/125000)⟩⟩, ⟨.polynomial 60, [0], ⟨123, true, (20919/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [21, 33, 38, 12, 14, 37, 31], ⟨456, true, (33379/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [25, 30, 17, 5, 2, 37], ⟨347, true, (245237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [26, 31, 18, 6, 2, 24], ⟨137, false, (478439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [27, 32, 19, 7, 44, 22], ⟨479, true, (105691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [27, 6, 15, 46, 28, 23], ⟨146, false, (563773/1000000)⟩⟩]
def state32 : List Endpoint := [⟨146, false, (563773/1000000)⟩, ⟨479, true, (105691/1000000)⟩, ⟨137, false, (478439/1000000)⟩, ⟨347, true, (245237/1000000)⟩, ⟨456, true, (33379/250000)⟩, ⟨123, true, (20919/125000)⟩, ⟨234, true, (20919/125000)⟩, ⟨469, true, (299989/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [28, 1, 11, 9, 52, 20, 49], ⟨17, true, (144019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [28, 35, 9, 4, 7, 30], ⟨247, false, (23821/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [29, 36, 10, 5, 7, 50], ⟨127, true, (61709/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 37, 11, 6, 43, 40], ⟨157, true, (28601/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 19, 42, 43, 44, 17], ⟨356, true, (166451/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 20, 17, 39, 40, 38, 23], ⟨579, true, (129743/1000000)⟩⟩, ⟨.polynomial 40, [57, 5, 40], ⟨14, true, (330019/1000000)⟩⟩, ⟨.polynomial 43, [54, 52, 11], ⟨245, true, (79879/250000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (79879/250000)⟩, ⟨14, true, (330019/1000000)⟩, ⟨579, true, (129743/1000000)⟩, ⟨356, true, (166451/1000000)⟩, ⟨157, true, (28601/250000)⟩, ⟨127, true, (61709/250000)⟩, ⟨247, false, (23821/50000)⟩, ⟨17, true, (144019/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [52, 5, 4], ⟨125, true, (2839/6250)⟩⟩, ⟨.polynomial 45, [21, 10, 40], ⟨469, true, (29999/100000)⟩⟩, ⟨.polynomial 46, [42, 4, 41], ⟨569, true, (315743/1000000)⟩⟩, ⟨.polynomial 47, [58, 6, 56, 25, 36], ⟨236, true, (1988/15625)⟩⟩, ⟨.polynomial 49, [59, 1, 57, 2, 37], ⟨269, true, (104673/500000)⟩⟩, ⟨.polynomial 51, [52, 57, 51, 4, 21, 58, 43], ⟨167, true, (103321/1000000)⟩⟩, ⟨.polynomial 59, [9, 48, 46, 55, 52, 51, 14], ⟨357, true, (162313/1000000)⟩⟩, ⟨.polynomial 52, [7, 46, 60, 16, 62, 9, 40], ⟨279, true, (4717/25000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (4717/25000)⟩, ⟨357, true, (162313/1000000)⟩, ⟨167, true, (103321/1000000)⟩, ⟨269, true, (104673/500000)⟩, ⟨236, true, (1988/15625)⟩, ⟨569, true, (315743/1000000)⟩, ⟨469, true, (29999/100000)⟩, ⟨125, true, (2839/6250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨279, true, (4717/25000)⟩, ⟨357, true, (162313/1000000)⟩, ⟨167, true, (103321/1000000)⟩, ⟨269, true, (104673/500000)⟩, ⟨236, true, (1988/15625)⟩, ⟨14, true, (330019/1000000)⟩, ⟨127, true, (61709/250000)⟩, ⟨247, false, (23821/50000)⟩, ⟨479, true, (105691/1000000)⟩, ⟨247, true, (287299/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 9, 13, 14, 17, 25, 43, 44, 45, 50, 54, 55, 56, 59, 60, 62, 65, 66, 67, 68] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 55, [4, 17, 14], ⟨237, true, (19577/62500)⟩⟩, ⟨.polynomial 36, [0, 8], ⟨234, true, (167357/1000000)⟩⟩, ⟨.polynomial 60, [0], ⟨123, true, (167357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [15, 16, 9, 12, 0, 13], ⟨137, false, (239219/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [15, 12, 4, 13, 27, 9, 24], ⟨17, true, (72011/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [1, 7, 19, 20, 21, 6], ⟨356, true, (41613/250000)⟩⟩, ⟨.polynomial 40, [28, 1, 19], ⟨14, true, (165011/500000)⟩⟩]
def state35 : List Endpoint := [⟨14, true, (165011/500000)⟩, ⟨356, true, (41613/250000)⟩, ⟨17, true, (72011/500000)⟩, ⟨137, false, (239219/500000)⟩, ⟨123, true, (167357/1000000)⟩, ⟨234, true, (167357/1000000)⟩, ⟨237, true, (19577/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-165011/500000),[])]
def factor2 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-19577/62500),[])]
def factor3 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-41613/250000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-104673/500000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-4717/25000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (165011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((165011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (19577/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((19577/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (41613/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((41613/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (104673/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((104673/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (4717/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((4717/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(546473/1000000)), ((31/251),(238353/500000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((332851/1000000),(354089/500000)), ((43301/200000),(134121/250000)), ((62437/200000),(348469/500000)), ((115879/250000),(156699/200000)), ((142559/200000),1), ((31/251),(463951/1000000)), ((31/251),(231977/500000)), ((36731/50000),1)]

def box0 : Box := [((31/251),(546473/1000000)), ((31/251),(238353/500000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((332851/1000000),(710043/1000000)), ((43301/200000),(134121/250000)), ((62437/200000),(348469/500000)), ((115879/250000),(156699/200000)), ((142559/200000),1), ((31/251),(463951/1000000)), ((31/251),(231977/500000)), ((91781/125000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(463951/1000000)⟩, ⟨1,0,false,(546473/1000000)⟩, ⟨2,1,false,(238353/500000)⟩, ⟨3,6,false,(710043/1000000)⟩, ⟨4,6,true,(332851/1000000)⟩, ⟨5,8,true,(62437/200000)⟩, ⟨6,8,false,(348469/500000)⟩, ⟨0,10,true,(142559/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,13,true,(36731/50000)⟩, ⟨8,6,false,(354089/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact coordinate_bounds p hbox hs hstate35


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpm
