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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmpm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4914045809951/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-740896018721/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5719486943/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((574258263497/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2408319429037/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-891116550341/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3612016677029/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4326404159879/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb15
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht15⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41123541586767/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb16 := (Bracket.fact (5,2,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41123541586767/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (9,3,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨139, false, (41123541586767/62750000000000)⟩, ⟨138, false, (82246674257123/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41123541586767/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (20933734239/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (19569763413233/62750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (41123541586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41123541586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (82246674257123/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((82246674257123/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26005013037/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26005013037/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41123541586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41123541586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (20933734239/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((20933734239/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 0 3 5 true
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
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (19569763413233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-19569763413233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpm.Stage0.terminalBox 3 4 5 false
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
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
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
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    signed_clause hs C76.terms (by simpa [C76.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 48, 24], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [5, 35, 25], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [74, 64, 71, 70, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [75, 62, 73, 69, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [72, 60, 70, 65, 16], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [77, 43, 2, 60, 21], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [78, 43, 74, 58, 16], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [1, 47, 59, 48, 8], ⟨234, true, (4549/40000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (4549/40000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 39, 44, 43, 8], ⟨356, true, (34519/250000)⟩⟩, ⟨.polynomial 9, [1, 33, 57, 50, 15], ⟨347, true, (14561/62500)⟩⟩, ⟨.polynomial 10, [78, 55, 70, 65, 27], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [80, 34, 69, 61, 25], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [6, 36, 62, 46, 16], ⟨127, true, (46461/200000)⟩⟩, ⟨.polynomial 13, [54, 34, 46, 41, 15], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [81, 38, 78, 48, 12], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 15, [8, 41, 74, 55, 28], ⟨358, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46461/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (14561/62500)⟩, ⟨356, true, (34519/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 88, 50, 87, 6, 85, 20], ⟨27, true, (123397/1000000)⟩⟩, ⟨.polynomial 17, [58, 61, 41, 71, 51, 66, 15], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 18, [68, 50, 42, 72, 66, 53, 17], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [80, 49, 75, 8, 78, 51, 34], ⟨568, true, (154517/1000000)⟩⟩, ⟨.polynomial 20, [71, 51, 66, 59, 69, 56, 28], ⟨456, true, (21487/200000)⟩⟩, ⟨.polynomial 21, [76, 45, 66, 62, 74, 49, 27], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [13, 80, 83, 55, 17, 43, 38], ⟨169, true, (57207/500000)⟩⟩, ⟨.polynomial 23, [7, 80, 82, 55, 16, 43, 39], ⟨678, true, (47159/500000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (47159/500000)⟩, ⟨169, true, (57207/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨456, true, (21487/200000)⟩, ⟨568, true, (154517/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (123397/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 42, 10, 68, 12, 46, 29], ⟨167, true, (47967/500000)⟩⟩, ⟨.polynomial 25, [67, 0, 53, 57, 66, 45, 27], ⟨467, true, (100259/1000000)⟩⟩, ⟨.polynomial 26, [21, 83, 58], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 27, [91, 12, 51], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [77, 74, 7], ⟨245, true, (58687/200000)⟩⟩, ⟨.polynomial 29, [35, 78, 11], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 30, [36, 17, 54], ⟨247, false, (55119/100000)⟩⟩, ⟨.polynomial 31, [80, 75, 5], ⟨247, true, (286259/1000000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (286259/1000000)⟩, ⟨247, false, (55119/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (58687/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [78, 75, 12], ⟨258, true, (340517/1000000)⟩⟩, ⟨.polynomial 33, [37, 23, 57], ⟨137, false, (550519/1000000)⟩⟩, ⟨.polynomial 34, [69, 66, 9], ⟨137, true, (140967/500000)⟩⟩, ⟨.polynomial 35, [70, 66, 12], ⟨139, true, (150207/500000)⟩⟩, ⟨.polynomial 36, [60, 10, 11], ⟨146, true, (289193/1000000)⟩⟩, ⟨.polynomial 37, [90, 3], ⟨123, true, (64429/500000)⟩⟩, ⟨.polynomial 38, [91, 7], ⟨234, true, (5147/40000)⟩⟩, ⟨.polynomial 39, [80], ⟨145, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨234, true, (5147/40000)⟩, ⟨123, true, (64429/500000)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (150207/500000)⟩, ⟨137, true, (140967/500000)⟩, ⟨137, false, (550519/1000000)⟩, ⟨258, true, (340517/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨234, true, (5147/40000)⟩, ⟨123, true, (64429/500000)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (150207/500000)⟩, ⟨137, true, (140967/500000)⟩, ⟨258, true, (340517/1000000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨247, false, (55119/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (58687/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨27, true, (123397/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46461/200000)⟩, ⟨356, true, (34519/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41123541586767/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 25, 26, 27, 31, 33, 35, 36, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 71, 72, 75, 78, 80, 81, 82, 84, 85, 86, 87, 89, 90, 92, 93, 96, 97, 98, 99, 100, 101, 103, 104, 105, 108, 109, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [54], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [41, 60, 71, 19, 78, 40], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [42, 61, 72, 20, 28, 39], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [43, 62, 73, 21, 72, 9], ⟨578, true, (69717/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 27, 75, 29, 72, 8, 48], ⟨169, true, (79511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 21, 75, 17, 77, 60, 52], ⟨478, true, (123251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 58, 73, 31, 78, 61, 0], ⟨468, true, (125533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 59, 74, 32, 76, 26, 3], ⟨568, true, (96463/500000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (96463/500000)⟩, ⟨468, true, (125533/1000000)⟩, ⟨478, true, (123251/1000000)⟩, ⟨169, true, (79511/500000)⟩, ⟨578, true, (69717/500000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [45, 0, 74, 79, 83, 32], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 24, 75, 76, 86, 74, 73], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [44, 62, 68, 0, 20, 67, 58], ⟨456, true, (32351/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [43, 0, 71, 73, 41, 57], ⟨469, false, (307267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [43, 57, 34, 19, 13, 68], ⟨347, true, (24031/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [44, 58, 35, 20, 15, 42], ⟨137, false, (483563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [45, 59, 36, 21, 75, 35], ⟨479, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [23, 28, 73, 77, 91, 26, 35], ⟨16, true, (127711/1000000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (127711/1000000)⟩, ⟨479, true, (4421/40000)⟩, ⟨137, false, (483563/1000000)⟩, ⟨347, true, (24031/100000)⟩, ⟨469, false, (307267/500000)⟩, ⟨456, true, (32351/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨36, true, (1634/15625)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [45, 19, 69, 33, 15, 16], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [46, 62, 22, 4, 18, 48], ⟨247, false, (121977/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 63, 23, 5, 20, 81], ⟨127, true, (47381/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [48, 64, 24, 6, 18, 19], ⟨457, false, (51893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 65, 25, 7, 74, 69], ⟨157, true, (113363/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 35, 73, 74, 75, 37], ⟨356, true, (160887/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 36, 35, 67, 68, 66, 64], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 64, 8, 36, 34, 7, 91], ⟨17, true, (128883/1000000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (128883/1000000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (160887/1000000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨127, true, (47381/200000)⟩, ⟨247, false, (121977/250000)⟩, ⟨456, false, (273533/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨17, true, (128883/1000000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨356, true, (160887/1000000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨127, true, (47381/200000)⟩, ⟨247, false, (121977/250000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨16, true, (127711/1000000)⟩, ⟨479, true, (4421/40000)⟩, ⟨137, false, (483563/1000000)⟩, ⟨347, true, (24031/100000)⟩, ⟨456, true, (32351/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨568, true, (96463/500000)⟩, ⟨468, true, (125533/1000000)⟩, ⟨169, true, (79511/500000)⟩, ⟨137, true, (140967/500000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 29, 31, 37, 40, 41, 43, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [63, 0, 39], ⟨14, true, (314883/1000000)⟩⟩, ⟨.polynomial 42, [65, 58, 17], ⟨48, true, (311533/1000000)⟩⟩, ⟨.polynomial 43, [15, 54, 4], ⟨235, true, (187253/500000)⟩⟩, ⟨.polynomial 44, [16, 53, 48], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 45, [58, 56, 16], ⟨245, true, (78851/250000)⟩⟩, ⟨.polynomial 46, [56, 10, 8], ⟨125, true, (110817/250000)⟩⟩, ⟨.polynomial 47, [17, 49, 15], ⟨349, true, (88767/200000)⟩⟩, ⟨.polynomial 48, [28, 50, 8], ⟨359, true, (179011/500000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (179011/500000)⟩, ⟨349, true, (88767/200000)⟩, ⟨125, true, (110817/250000)⟩, ⟨245, true, (78851/250000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨235, true, (187253/500000)⟩, ⟨48, true, (311533/1000000)⟩, ⟨14, true, (314883/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [54, 52, 25], ⟨139, true, (172511/500000)⟩⟩, ⟨.polynomial 50, [29, 18, 45], ⟨469, true, (37973/125000)⟩⟩, ⟨.polynomial 51, [47, 11, 46], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 6, [78, 34, 76, 67, 41], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 13, [61, 50, 3, 54, 36], ⟨149, true, (122253/1000000)⟩⟩, ⟨.polynomial 52, [67, 15, 65, 35, 20], ⟨236, true, (121513/1000000)⟩⟩, ⟨.polynomial 53, [68, 29, 66, 30, 21], ⟨268, true, (54137/500000)⟩⟩, ⟨.polynomial 54, [69, 4, 67, 5, 22], ⟨269, true, (208163/1000000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (208163/1000000)⟩, ⟨268, true, (54137/500000)⟩, ⟨236, true, (121513/1000000)⟩, ⟨149, true, (122253/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨469, true, (37973/125000)⟩, ⟨139, true, (172511/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [79, 67, 77, 35, 20], ⟨27, true, (84961/500000)⟩⟩, ⟨.polynomial 15, [5, 58, 77, 65, 50], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 56, [56, 32, 9, 80, 10, 26, 42], ⟨69, true, (173087/1000000)⟩⟩, ⟨.polynomial 57, [65, 70, 64, 13, 37, 71, 49], ⟨167, true, (50527/500000)⟩⟩, ⟨.polynomial 20, [15, 64, 72, 13, 74, 12, 49], ⟨456, true, (13799/100000)⟩⟩, ⟨.polynomial 20, [16, 65, 73, 14, 75, 13, 28], ⟨239, true, (379863/1000000)⟩⟩, ⟨.polynomial 58, [77, 65, 61, 0, 41, 13, 47], ⟨127, true, (240611/1000000)⟩⟩, ⟨.polynomial 59, [77, 66, 73, 16, 42, 67, 52], ⟨467, true, (50829/500000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (50829/500000)⟩, ⟨127, true, (240611/1000000)⟩, ⟨239, true, (379863/1000000)⟩, ⟨456, true, (13799/100000)⟩, ⟨167, true, (50527/500000)⟩, ⟨69, true, (173087/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨27, true, (84961/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [21, 63, 75, 73, 20, 66, 52], ⟨357, true, (78289/500000)⟩⟩, ⟨.polynomial 60, [7, 6, 85, 69, 13, 14, 59], ⟨689, true, (127361/1000000)⟩⟩, ⟨.polynomial 61, [21, 62, 78, 35, 80, 27, 33], ⟨279, true, (46613/250000)⟩⟩, ⟨.polynomial 62, [10, 88, 78], ⟨25, true, (177961/500000)⟩⟩, ⟨.polynomial 63, [62, 89, 3], ⟨37, false, (626917/1000000)⟩⟩, ⟨.polynomial 64, [15, 79, 74], ⟨237, true, (307513/1000000)⟩⟩, ⟨.polynomial 65, [16, 14, 74], ⟨239, true, (105669/250000)⟩⟩, ⟨.polynomial 28, [85, 83, 10], ⟨245, true, (32399/100000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (32399/100000)⟩, ⟨239, true, (105669/250000)⟩, ⟨237, true, (307513/1000000)⟩, ⟨37, false, (626917/1000000)⟩, ⟨25, true, (177961/500000)⟩, ⟨279, true, (46613/250000)⟩, ⟨689, true, (127361/1000000)⟩, ⟨357, true, (78289/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [86, 82, 8], ⟨247, true, (143829/500000)⟩⟩, ⟨.polynomial 32, [85, 18, 48], ⟨258, true, (1971/5000)⟩⟩, ⟨.polynomial 34, [80, 79, 14], ⟨137, true, (143527/500000)⟩⟩, ⟨.polynomial 66, [11, 44, 71], ⟨469, true, (305183/1000000)⟩⟩, ⟨.polynomial 37, [6, 46], ⟨123, true, (81077/500000)⟩⟩, ⟨.polynomial 38, [7, 43], ⟨234, true, (10053/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 89, 99, 21, 98, 4], ⟨578, true, (14667/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 41, 101, 53, 37, 87, 80], ⟨468, true, (133113/1000000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (133113/1000000)⟩, ⟨578, true, (14667/100000)⟩, ⟨234, true, (10053/62500)⟩, ⟨123, true, (81077/500000)⟩, ⟨469, true, (305183/1000000)⟩, ⟨137, true, (143527/500000)⟩, ⟨258, true, (1971/5000)⟩, ⟨247, true, (143829/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (133113/1000000)⟩, ⟨578, true, (14667/100000)⟩, ⟨234, true, (10053/62500)⟩, ⟨123, true, (81077/500000)⟩, ⟨469, true, (305183/1000000)⟩, ⟨137, true, (143527/500000)⟩, ⟨247, true, (143829/500000)⟩, ⟨245, true, (32399/100000)⟩, ⟨239, true, (105669/250000)⟩, ⟨37, false, (626917/1000000)⟩, ⟨25, true, (177961/500000)⟩, ⟨279, true, (46613/250000)⟩, ⟨689, true, (127361/1000000)⟩, ⟨357, true, (78289/500000)⟩, ⟨467, true, (50829/500000)⟩, ⟨127, true, (240611/1000000)⟩, ⟨167, true, (50527/500000)⟩, ⟨69, true, (173087/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨269, true, (208163/1000000)⟩, ⟨149, true, (122253/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨139, true, (172511/500000)⟩, ⟨14, true, (314883/1000000)⟩, ⟨356, true, (160887/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 27, 28, 29, 31, 39, 42, 47, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 25, 66, 27, 63, 23, 42], ⟨169, true, (86611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [10, 50, 63, 28, 65, 19, 2], ⟨568, true, (194389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [38, 0, 63, 68, 71, 23], ⟨36, true, (52381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [38, 15, 20, 64, 74, 63, 11], ⟨236, true, (6399/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [36, 47, 19, 10, 6, 57], ⟨347, true, (244831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [37, 48, 20, 11, 8, 35], ⟨137, false, (478631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [38, 49, 21, 12, 63, 26], ⟨479, true, (56879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 11, 26, 65, 77, 31, 70], ⟨16, true, (4553/31250)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (4553/31250)⟩, ⟨479, true, (56879/500000)⟩, ⟨137, false, (478631/1000000)⟩, ⟨347, true, (244831/1000000)⟩, ⟨236, true, (6399/50000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (194389/1000000)⟩, ⟨169, true, (86611/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [39, 12, 27, 66, 40, 28], ⟨146, false, (14059/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 2, 20, 15, 79, 33, 72], ⟨17, true, (701/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 53, 15, 5, 12, 42], ⟨247, false, (239687/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [41, 54, 16, 6, 14, 70], ⟨127, true, (61123/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 55, 17, 7, 63, 58], ⟨157, true, (22817/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 0, 18, 26, 84, 23, 83], ⟨27, true, (179107/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 30, 63, 64, 65, 27], ⟨356, true, (16527/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 31, 29, 58, 59, 57, 37], ⟨579, true, (128633/1000000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (128633/1000000)⟩, ⟨356, true, (16527/100000)⟩, ⟨27, true, (179107/1000000)⟩, ⟨157, true, (22817/200000)⟩, ⟨127, true, (61123/250000)⟩, ⟨247, false, (239687/500000)⟩, ⟨17, true, (701/5000)⟩, ⟨146, false, (14059/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 67, [2, 81, 71], ⟨25, true, (365107/1000000)⟩⟩, ⟨.polynomial 68, [14, 79, 66], ⟨37, true, (145381/500000)⟩⟩, ⟨.polynomial 41, [85, 8, 61], ⟨14, true, (1631/5000)⟩⟩, ⟨.polynomial 42, [87, 80, 19], ⟨48, true, (319113/1000000)⟩⟩, ⟨.polynomial 44, [16, 74, 69], ⟨237, true, (15699/50000)⟩⟩, ⟨.polynomial 69, [17, 40, 69], ⟨239, true, (429143/1000000)⟩⟩, ⟨.polynomial 46, [77, 10, 9], ⟨125, true, (451577/1000000)⟩⟩, ⟨.polynomial 47, [18, 70, 16], ⟨349, true, (451589/1000000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (451589/1000000)⟩, ⟨125, true, (451577/1000000)⟩, ⟨239, true, (429143/1000000)⟩, ⟨237, true, (15699/50000)⟩, ⟨48, true, (319113/1000000)⟩, ⟨14, true, (1631/5000)⟩, ⟨37, true, (145381/500000)⟩, ⟨25, true, (365107/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 48, [37, 71, 8], ⟨359, true, (378211/1000000)⟩⟩, ⟨.polynomial 49, [75, 73, 24], ⟨139, true, (179611/500000)⟩⟩, ⟨.polynomial 50, [40, 19, 66], ⟨469, true, (4819/15625)⟩⟩, ⟨.polynomial 51, [68, 11, 67], ⟨569, true, (314633/1000000)⟩⟩, ⟨.polynomial 6, [99, 46, 97, 88, 62], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 13, [82, 71, 3, 75, 57], ⟨149, true, (62127/500000)⟩⟩, ⟨.polynomial 53, [88, 28, 86, 30, 56], ⟨268, true, (111349/1000000)⟩⟩, ⟨.polynomial 54, [89, 3, 87, 4, 57], ⟨269, true, (211833/1000000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (211833/1000000)⟩, ⟨268, true, (111349/1000000)⟩, ⟨149, true, (62127/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (314633/1000000)⟩, ⟨469, true, (4819/15625)⟩, ⟨139, true, (179611/500000)⟩, ⟨359, true, (378211/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [3, 77, 96, 84, 69], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 56, [75, 30, 7, 99, 8, 25, 61], ⟨69, true, (188329/1000000)⟩⟩, ⟨.polynomial 70, [31, 89, 83, 17, 16, 90, 68], ⟨67, true, (93943/1000000)⟩⟩, ⟨.polynomial 57, [85, 90, 84, 12, 40, 91, 69], ⟨167, true, (102713/1000000)⟩⟩, ⟨.polynomial 20, [43, 84, 92, 12, 94, 11, 69], ⟨456, true, (71251/500000)⟩⟩, ⟨.polynomial 58, [96, 84, 80, 15, 43, 11, 66], ⟨127, true, (50339/200000)⟩⟩, ⟨.polynomial 59, [96, 85, 92, 14, 44, 86, 71], ⟨467, true, (102789/1000000)⟩⟩, ⟨.polynomial 71, [24, 82, 80, 92, 88, 85, 30], ⟨357, true, (81263/500000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (81263/500000)⟩, ⟨467, true, (102789/1000000)⟩, ⟨127, true, (50339/200000)⟩, ⟨456, true, (71251/500000)⟩, ⟨167, true, (102713/1000000)⟩, ⟨67, true, (93943/1000000)⟩, ⟨69, true, (188329/1000000)⟩, ⟨358, true, (1528/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (81263/500000)⟩, ⟨467, true, (102789/1000000)⟩, ⟨127, true, (50339/200000)⟩, ⟨456, true, (71251/500000)⟩, ⟨167, true, (102713/1000000)⟩, ⟨67, true, (93943/1000000)⟩, ⟨69, true, (188329/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨269, true, (211833/1000000)⟩, ⟨268, true, (111349/1000000)⟩, ⟨149, true, (62127/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (314633/1000000)⟩, ⟨139, true, (179611/500000)⟩, ⟨237, true, (15699/50000)⟩, ⟨48, true, (319113/1000000)⟩, ⟨14, true, (1631/5000)⟩, ⟨25, true, (365107/1000000)⟩, ⟨579, true, (128633/1000000)⟩, ⟨356, true, (16527/100000)⟩, ⟨27, true, (179107/1000000)⟩, ⟨247, false, (239687/500000)⟩, ⟨479, true, (56879/500000)⟩, ⟨137, false, (478631/1000000)⟩, ⟨236, true, (6399/50000)⟩, ⟨36, true, (52381/500000)⟩, ⟨568, true, (194389/1000000)⟩, ⟨245, true, (32399/100000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 19, 20, 21, 23, 24, 25, 26, 29, 33, 34, 36, 37, 38, 47, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 60, [7, 6, 63, 48, 11, 12, 38], ⟨689, true, (16219/125000)⟩⟩, ⟨.polynomial 61, [28, 41, 57, 23, 59, 19, 29], ⟨279, true, (192567/1000000)⟩⟩, ⟨.polynomial 63, [40, 66, 2], ⟨37, false, (620969/1000000)⟩⟩, ⟨.polynomial 26, [28, 8, 52], ⟨37, true, (58341/200000)⟩⟩, ⟨.polynomial 72, [68, 9, 45], ⟨56, true, (279943/1000000)⟩⟩, ⟨.polynomial 65, [29, 13, 53], ⟨239, true, (432813/1000000)⟩⟩, ⟨.polynomial 28, [64, 62, 9], ⟨245, true, (164251/500000)⟩⟩, ⟨.polynomial 31, [65, 61, 8], ⟨247, true, (288789/1000000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (288789/1000000)⟩, ⟨245, true, (164251/500000)⟩, ⟨239, true, (432813/1000000)⟩, ⟨56, true, (279943/1000000)⟩, ⟨37, true, (58341/200000)⟩, ⟨37, false, (620969/1000000)⟩, ⟨279, true, (192567/1000000)⟩, ⟨689, true, (16219/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 32, [64, 17, 34], ⟨258, true, (199369/500000)⟩⟩, ⟨.polynomial 34, [59, 58, 13], ⟨137, true, (288713/1000000)⟩⟩, ⟨.polynomial 66, [11, 32, 50], ⟨469, true, (309547/1000000)⟩⟩, ⟨.polynomial 37, [25, 34], ⟨123, true, (83539/500000)⟩⟩, ⟨.polynomial 38, [26, 33], ⟨234, true, (3337/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 68, 77, 33, 76, 4], ⟨578, true, (73641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 33, 9, 39, 29, 66, 59], ⟨468, true, (27127/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 34, 10, 40, 77, 28, 57], ⟨169, true, (44507/250000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (44507/250000)⟩, ⟨468, true, (27127/200000)⟩, ⟨578, true, (73641/500000)⟩, ⟨234, true, (3337/20000)⟩, ⟨123, true, (83539/500000)⟩, ⟨469, true, (309547/1000000)⟩, ⟨137, true, (288713/1000000)⟩, ⟨258, true, (199369/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 16, 80, 12, 78, 29, 58], ⟨179, true, (121247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 66, 22, 42, 80, 24, 3], ⟨568, true, (24429/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [55, 0, 79, 13, 85, 29], ⟨36, true, (10487/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 18, 25, 80, 88, 79, 13], ⟨236, true, (25811/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 63, 22, 12, 7, 73], ⟨347, true, (61591/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [54, 64, 23, 13, 9, 52], ⟨137, false, (238489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 65, 24, 14, 79, 32], ⟨479, true, (7161/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [55, 12, 31, 81, 91, 39, 85], ⟨16, true, (1867/12500)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (1867/12500)⟩, ⟨479, true, (7161/62500)⟩, ⟨137, false, (238489/500000)⟩, ⟨347, true, (61591/250000)⟩, ⟨236, true, (25811/200000)⟩, ⟨36, true, (10487/100000)⟩, ⟨568, true, (24429/125000)⟩, ⟨179, true, (121247/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 13, 32, 82, 57, 34], ⟨146, false, (279239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 2, 23, 17, 93, 41, 87], ⟨17, true, (72117/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [57, 69, 16, 5, 13, 59], ⟨247, false, (238539/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 70, 17, 6, 78, 73], ⟨157, true, (57159/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 0, 18, 28, 97, 45, 96], ⟨27, true, (18263/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 33, 78, 79, 80, 29], ⟨356, true, (167003/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 34, 31, 73, 74, 72, 42], ⟨579, true, (129907/1000000)⟩⟩, ⟨.polynomial 67, [2, 95, 86], ⟨25, true, (36863/100000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (36863/100000)⟩, ⟨579, true, (129907/1000000)⟩, ⟨356, true, (167003/1000000)⟩, ⟨27, true, (18263/100000)⟩, ⟨157, true, (57159/500000)⟩, ⟨247, false, (238539/500000)⟩, ⟨17, true, (72117/500000)⟩, ⟨146, false, (279239/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [13, 37, 81], ⟨37, true, (291813/1000000)⟩⟩, ⟨.polynomial 41, [98, 7, 76], ⟨14, true, (165117/500000)⟩⟩, ⟨.polynomial 42, [100, 95, 19], ⟨48, true, (64327/200000)⟩⟩, ⟨.polynomial 44, [15, 89, 84], ⟨237, true, (63011/200000)⟩⟩, ⟨.polynomial 69, [16, 44, 84], ⟨239, true, (13559/31250)⟩⟩, ⟨.polynomial 46, [92, 39, 9], ⟨125, true, (459013/1000000)⟩⟩, ⟨.polynomial 73, [93, 36, 7], ⟨259, true, (207737/500000)⟩⟩, ⟨.polynomial 47, [18, 86, 16], ⟨349, true, (22697/50000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (22697/50000)⟩, ⟨259, true, (207737/500000)⟩, ⟨125, true, (459013/1000000)⟩, ⟨239, true, (13559/31250)⟩, ⟨237, true, (63011/200000)⟩, ⟨48, true, (64327/200000)⟩, ⟨14, true, (165117/500000)⟩, ⟨37, true, (291813/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨349, true, (22697/50000)⟩, ⟨259, true, (207737/500000)⟩, ⟨125, true, (459013/1000000)⟩, ⟨239, true, (13559/31250)⟩, ⟨237, true, (63011/200000)⟩, ⟨48, true, (64327/200000)⟩, ⟨14, true, (165117/500000)⟩, ⟨37, true, (291813/1000000)⟩, ⟨25, true, (36863/100000)⟩, ⟨579, true, (129907/1000000)⟩, ⟨356, true, (167003/1000000)⟩, ⟨27, true, (18263/100000)⟩, ⟨247, false, (238539/500000)⟩, ⟨146, false, (279239/500000)⟩, ⟨16, true, (1867/12500)⟩, ⟨479, true, (7161/62500)⟩, ⟨137, false, (238489/500000)⟩, ⟨236, true, (25811/200000)⟩, ⟨36, true, (10487/100000)⟩, ⟨568, true, (24429/125000)⟩, ⟨179, true, (121247/1000000)⟩, ⟨169, true, (44507/250000)⟩, ⟨468, true, (27127/200000)⟩, ⟨137, true, (288713/1000000)⟩, ⟨247, true, (288789/1000000)⟩, ⟨245, true, (164251/500000)⟩, ⟨56, true, (279943/1000000)⟩, ⟨357, true, (81263/500000)⟩, ⟨467, true, (102789/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 30, 32, 33, 35, 40, 41, 47, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [27, 50, 9], ⟨359, true, (385433/1000000)⟩⟩, ⟨.polynomial 49, [54, 52, 22], ⟨139, true, (91007/250000)⟩⟩, ⟨.polynomial 50, [30, 17, 45], ⟨469, true, (62073/200000)⟩⟩, ⟨.polynomial 51, [47, 12, 46], ⟨569, true, (315907/1000000)⟩⟩, ⟨.polynomial 13, [60, 49, 2, 53, 36], ⟨149, true, (124931/1000000)⟩⟩, ⟨.polynomial 53, [66, 24, 64, 27, 36], ⟨268, true, (112561/1000000)⟩⟩, ⟨.polynomial 54, [67, 2, 65, 3, 37], ⟨269, true, (212929/1000000)⟩⟩, ⟨.polynomial 56, [52, 25, 5, 33, 6, 21, 39], ⟨69, true, (96537/500000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (96537/500000)⟩, ⟨269, true, (212929/1000000)⟩, ⟨268, true, (112561/1000000)⟩, ⟨149, true, (124931/1000000)⟩, ⟨569, true, (315907/1000000)⟩, ⟨469, true, (62073/200000)⟩, ⟨139, true, (91007/250000)⟩, ⟨359, true, (385433/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [26, 66, 60, 16, 15, 67, 46], ⟨67, true, (47261/500000)⟩⟩, ⟨.polynomial 57, [62, 67, 61, 11, 32, 68, 47], ⟨167, true, (25959/250000)⟩⟩, ⟨.polynomial 20, [35, 61, 69, 10, 71, 9, 47], ⟨456, true, (144241/1000000)⟩⟩, ⟨.polynomial 58, [73, 61, 57, 14, 35, 9, 44], ⟨127, true, (254403/1000000)⟩⟩, ⟨.polynomial 59, [73, 62, 69, 12, 36, 63, 49], ⟨467, true, (103219/1000000)⟩⟩, ⟨.polynomial 71, [23, 59, 57, 69, 65, 62, 26], ⟨357, true, (20493/125000)⟩⟩, ⟨.polynomial 74, [39, 34, 61, 2, 15, 60, 49], ⟨157, true, (116519/1000000)⟩⟩, ⟨.polynomial 60, [44, 7, 81, 66, 45, 11, 56], ⟨689, true, (16303/125000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (16303/125000)⟩, ⟨157, true, (116519/1000000)⟩, ⟨357, true, (20493/125000)⟩, ⟨467, true, (103219/1000000)⟩, ⟨127, true, (254403/1000000)⟩, ⟨456, true, (144241/1000000)⟩, ⟨167, true, (25959/250000)⟩, ⟨67, true, (47261/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 61, [41, 59, 75, 31, 77, 25, 47], ⟨279, true, (48703/250000)⟩⟩, ⟨.polynomial 63, [58, 84, 3], ⟨37, false, (619551/1000000)⟩⟩, ⟨.polynomial 26, [36, 9, 70], ⟨37, true, (36549/125000)⟩⟩, ⟨.polynomial 72, [86, 10, 63], ⟨56, true, (140261/500000)⟩⟩, ⟨.polynomial 65, [37, 13, 71], ⟨239, true, (54373/125000)⟩⟩, ⟨.polynomial 28, [82, 80, 10], ⟨245, true, (330241/1000000)⟩⟩, ⟨.polynomial 31, [83, 79, 9], ⟨247, true, (289219/1000000)⟩⟩, ⟨.polynomial 75, [81, 11, 8], ⟨125, true, (231961/500000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (231961/500000)⟩, ⟨247, true, (289219/1000000)⟩, ⟨245, true, (330241/1000000)⟩, ⟨239, true, (54373/125000)⟩, ⟨56, true, (140261/500000)⟩, ⟨37, true, (36549/125000)⟩, ⟨37, false, (619551/1000000)⟩, ⟨279, true, (48703/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [83, 18, 43], ⟨258, true, (400993/1000000)⟩⟩, ⟨.polynomial 34, [78, 77, 15], ⟨137, true, (72459/250000)⟩⟩, ⟨.polynomial 66, [13, 41, 69], ⟨469, true, (62159/200000)⟩⟩, ⟨.polynomial 37, [31, 43], ⟨123, true, (168159/1000000)⟩⟩, ⟨.polynomial 38, [32, 40], ⟨234, true, (2627/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 87, 96, 40, 95, 4], ⟨578, true, (73793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 40, 10, 48, 35, 85, 78], ⟨468, true, (136563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 41, 11, 49, 96, 29, 76], ⟨169, true, (89871/500000)⟩⟩]
def state26 : List Endpoint := [⟨169, true, (89871/500000)⟩, ⟨468, true, (136563/1000000)⟩, ⟨578, true, (73793/500000)⟩, ⟨234, true, (2627/15625)⟩, ⟨123, true, (168159/1000000)⟩, ⟨469, true, (62159/200000)⟩, ⟨137, true, (72459/250000)⟩, ⟨258, true, (400993/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 18, 99, 13, 97, 30, 77], ⟨179, true, (121757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 85, 24, 51, 99, 62, 3], ⟨568, true, (48929/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [74, 0, 98, 14, 104, 64], ⟨36, true, (52467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 19, 27, 99, 107, 98, 14], ⟨236, true, (64643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 82, 24, 13, 7, 92], ⟨347, true, (6171/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [73, 83, 25, 14, 9, 71], ⟨137, false, (476433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 84, 26, 15, 98, 33], ⟨479, true, (5743/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [74, 12, 32, 100, 110, 45, 104], ⟨16, true, (150631/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (150631/1000000)⟩, ⟨479, true, (5743/50000)⟩, ⟨137, false, (476433/1000000)⟩, ⟨347, true, (6171/25000)⟩, ⟨236, true, (64643/500000)⟩, ⟨36, true, (52467/500000)⟩, ⟨568, true, (48929/250000)⟩, ⟨179, true, (121757/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨16, true, (150631/1000000)⟩, ⟨479, true, (5743/50000)⟩, ⟨137, false, (476433/1000000)⟩, ⟨347, true, (6171/25000)⟩, ⟨236, true, (64643/500000)⟩, ⟨36, true, (52467/500000)⟩, ⟨568, true, (48929/250000)⟩, ⟨179, true, (121757/1000000)⟩, ⟨169, true, (89871/500000)⟩, ⟨468, true, (136563/1000000)⟩, ⟨234, true, (2627/15625)⟩, ⟨469, true, (62159/200000)⟩, ⟨137, true, (72459/250000)⟩, ⟨125, true, (231961/500000)⟩, ⟨247, true, (289219/1000000)⟩, ⟨245, true, (330241/1000000)⟩, ⟨56, true, (140261/500000)⟩, ⟨279, true, (48703/250000)⟩, ⟨157, true, (116519/1000000)⟩, ⟨357, true, (20493/125000)⟩, ⟨467, true, (103219/1000000)⟩, ⟨167, true, (25959/250000)⟩, ⟨67, true, (47261/500000)⟩, ⟨269, true, (212929/1000000)⟩, ⟨149, true, (124931/1000000)⟩, ⟨569, true, (315907/1000000)⟩, ⟨14, true, (165117/500000)⟩, ⟨25, true, (36863/100000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 20, 23, 25, 26, 27, 30, 31, 33, 35, 36, 46, 48, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 11, 23, 60, 35, 24], ⟨146, false, (55731/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 2, 18, 15, 71, 27, 65], ⟨17, true, (2277/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [35, 47, 14, 5, 12, 37], ⟨247, false, (475819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 21, 15, 22, 74, 30, 73], ⟨27, true, (11509/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 25, 55, 56, 57, 23], ⟨356, true, (167471/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 26, 25, 50, 51, 49, 30], ⟨579, true, (130197/1000000)⟩⟩, ⟨.polynomial 67, [2, 72, 63], ⟨25, true, (11567/31250)⟩⟩, ⟨.polynomial 68, [12, 29, 58], ⟨37, true, (36557/125000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (36557/125000)⟩, ⟨25, true, (11567/31250)⟩, ⟨579, true, (130197/1000000)⟩, ⟨356, true, (167471/1000000)⟩, ⟨27, true, (11509/62500)⟩, ⟨247, false, (475819/1000000)⟩, ⟨17, true, (2277/15625)⟩, ⟨146, false, (55731/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [75, 6, 53], ⟨14, true, (20733/62500)⟩⟩, ⟨.polynomial 42, [77, 72, 18], ⟨48, true, (322563/1000000)⟩⟩, ⟨.polynomial 44, [14, 66, 61], ⟨237, true, (157643/500000)⟩⟩, ⟨.polynomial 69, [15, 34, 61], ⟨239, true, (87043/200000)⟩⟩, ⟨.polynomial 73, [69, 29, 6], ⟨259, true, (418009/1000000)⟩⟩, ⟨.polynomial 47, [16, 62, 14], ⟨349, true, (4547/10000)⟩⟩, ⟨.polynomial 48, [33, 63, 8], ⟨359, true, (387141/1000000)⟩⟩, ⟨.polynomial 49, [67, 65, 23], ⟨139, true, (182871/500000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (182871/500000)⟩, ⟨359, true, (387141/1000000)⟩, ⟨349, true, (4547/10000)⟩, ⟨259, true, (418009/1000000)⟩, ⟨239, true, (87043/200000)⟩, ⟨237, true, (157643/500000)⟩, ⟨48, true, (322563/1000000)⟩, ⟨14, true, (20733/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [36, 17, 58], ⟨469, true, (311079/1000000)⟩⟩, ⟨.polynomial 51, [60, 11, 59], ⟨569, true, (316197/1000000)⟩⟩, ⟨.polynomial 13, [73, 62, 2, 66, 49], ⟨149, true, (31293/250000)⟩⟩, ⟨.polynomial 53, [79, 25, 77, 28, 49], ⟨268, true, (112973/1000000)⟩⟩, ⟨.polynomial 54, [80, 2, 78, 3, 50], ⟨269, true, (213271/1000000)⟩⟩, ⟨.polynomial 56, [65, 26, 5, 37, 6, 21, 52], ⟨69, true, (97361/500000)⟩⟩, ⟨.polynomial 70, [27, 79, 73, 15, 14, 80, 59], ⟨67, true, (23699/250000)⟩⟩, ⟨.polynomial 57, [75, 80, 74, 36, 35, 81, 60], ⟨167, true, (104581/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (104581/1000000)⟩, ⟨67, true, (23699/250000)⟩, ⟨69, true, (97361/500000)⟩, ⟨269, true, (213271/1000000)⟩, ⟨268, true, (112973/1000000)⟩, ⟨149, true, (31293/250000)⟩, ⟨569, true, (316197/1000000)⟩, ⟨469, true, (311079/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [39, 74, 82, 10, 84, 9, 60], ⟨456, true, (144761/1000000)⟩⟩, ⟨.polynomial 58, [86, 74, 70, 13, 39, 9, 57], ⟨127, true, (127671/500000)⟩⟩, ⟨.polynomial 59, [86, 75, 82, 12, 40, 76, 62], ⟨467, true, (51683/500000)⟩⟩, ⟨.polynomial 71, [22, 72, 70, 82, 78, 75, 26], ⟨357, true, (82183/500000)⟩⟩, ⟨.polynomial 74, [43, 35, 74, 2, 15, 73, 62], ⟨157, true, (2933/25000)⟩⟩, ⟨.polynomial 60, [57, 7, 94, 79, 58, 11, 69], ⟨689, true, (1633/12500)⟩⟩, ⟨.polynomial 61, [45, 72, 88, 31, 90, 24, 60], ⟨279, true, (97799/500000)⟩⟩, ⟨.polynomial 63, [71, 97, 3], ⟨37, false, (619129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, false, (619129/1000000)⟩, ⟨279, true, (97799/500000)⟩, ⟨689, true, (1633/12500)⟩, ⟨157, true, (2933/25000)⟩, ⟨357, true, (82183/500000)⟩, ⟨467, true, (51683/500000)⟩, ⟨127, true, (127671/500000)⟩, ⟨456, true, (144761/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨37, false, (619129/1000000)⟩, ⟨279, true, (97799/500000)⟩, ⟨689, true, (1633/12500)⟩, ⟨157, true, (2933/25000)⟩, ⟨357, true, (82183/500000)⟩, ⟨467, true, (51683/500000)⟩, ⟨127, true, (127671/500000)⟩, ⟨456, true, (144761/1000000)⟩, ⟨167, true, (104581/1000000)⟩, ⟨67, true, (23699/250000)⟩, ⟨69, true, (97361/500000)⟩, ⟨269, true, (213271/1000000)⟩, ⟨268, true, (112973/1000000)⟩, ⟨149, true, (31293/250000)⟩, ⟨569, true, (316197/1000000)⟩, ⟨139, true, (182871/500000)⟩, ⟨237, true, (157643/500000)⟩, ⟨48, true, (322563/1000000)⟩, ⟨14, true, (20733/62500)⟩, ⟨25, true, (11567/31250)⟩, ⟨356, true, (167471/1000000)⟩, ⟨27, true, (11509/62500)⟩, ⟨247, false, (475819/1000000)⟩, ⟨479, true, (5743/50000)⟩, ⟨236, true, (64643/500000)⟩, ⟨36, true, (52467/500000)⟩, ⟨568, true, (48929/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 23, 25, 27, 28, 29, 33, 36, 37, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [25, 9, 50], ⟨37, true, (29273/100000)⟩⟩, ⟨.polynomial 72, [66, 10, 43], ⟨56, true, (70199/250000)⟩⟩, ⟨.polynomial 65, [26, 13, 51], ⟨239, true, (435557/1000000)⟩⟩, ⟨.polynomial 28, [62, 60, 10], ⟨245, true, (330761/1000000)⟩⟩, ⟨.polynomial 31, [63, 59, 9], ⟨247, true, (144683/500000)⟩⟩, ⟨.polynomial 75, [61, 11, 8], ⟨125, true, (232831/500000)⟩⟩, ⟨.polynomial 32, [63, 18, 32], ⟨258, true, (401689/1000000)⟩⟩, ⟨.polynomial 34, [58, 57, 15], ⟨137, true, (290581/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (290581/1000000)⟩, ⟨258, true, (401689/1000000)⟩, ⟨125, true, (232831/500000)⟩, ⟨247, true, (144683/500000)⟩, ⟨245, true, (330761/1000000)⟩, ⟨239, true, (435557/1000000)⟩, ⟨56, true, (70199/250000)⟩, ⟨37, true, (29273/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [13, 31, 49], ⟨469, true, (155613/500000)⟩⟩, ⟨.polynomial 38, [25, 31], ⟨234, true, (168639/1000000)⟩⟩, ⟨.polynomial 76, [0], ⟨123, true, (168639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 67, 76, 32, 75, 4], ⟨578, true, (147679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 32, 10, 37, 29, 65, 58], ⟨468, true, (68431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 33, 11, 38, 76, 28, 56], ⟨169, true, (22547/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 18, 79, 13, 77, 29, 57], ⟨179, true, (121939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 65, 24, 40, 79, 42, 3], ⟨568, true, (48951/250000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (48951/250000)⟩, ⟨179, true, (121939/1000000)⟩, ⟨169, true, (22547/125000)⟩, ⟨468, true, (68431/500000)⟩, ⟨578, true, (147679/1000000)⟩, ⟨123, true, (168639/1000000)⟩, ⟨234, true, (168639/1000000)⟩, ⟨469, true, (155613/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [54, 0, 78, 14, 84, 44], ⟨36, true, (20993/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [54, 19, 27, 79, 87, 78, 14], ⟨236, true, (64673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [52, 62, 24, 13, 8, 72], ⟨347, true, (24701/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 63, 25, 14, 8, 51], ⟨137, false, (95247/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 64, 26, 15, 78, 33], ⟨479, true, (1437/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 12, 32, 80, 90, 39, 84], ⟨16, true, (151087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 13, 33, 81, 56, 35], ⟨146, false, (278471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 2, 24, 18, 92, 41, 86], ⟨17, true, (73137/500000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (73137/500000)⟩, ⟨146, false, (278471/500000)⟩, ⟨16, true, (151087/1000000)⟩, ⟨479, true, (1437/12500)⟩, ⟨137, false, (95247/200000)⟩, ⟨347, true, (24701/100000)⟩, ⟨236, true, (64673/500000)⟩, ⟨36, true, (20993/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [56, 68, 16, 5, 14, 58], ⟨247, false, (23751/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 28, 17, 29, 95, 44, 94], ⟨27, true, (2311/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 34, 76, 77, 78, 30], ⟨356, true, (167623/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 35, 32, 71, 72, 70, 41], ⟨579, true, (13027/100000)⟩⟩, ⟨.polynomial 67, [2, 93, 84], ⟨25, true, (1159/3125)⟩⟩, ⟨.polynomial 68, [12, 38, 79], ⟨37, true, (292761/1000000)⟩⟩, ⟨.polynomial 41, [96, 6, 74], ⟨14, true, (166137/500000)⟩⟩, ⟨.polynomial 42, [98, 93, 18], ⟨48, true, (161431/500000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (161431/500000)⟩, ⟨14, true, (166137/500000)⟩, ⟨37, true, (292761/1000000)⟩, ⟨25, true, (1159/3125)⟩, ⟨579, true, (13027/100000)⟩, ⟨356, true, (167623/1000000)⟩, ⟨27, true, (2311/12500)⟩, ⟨247, false, (23751/50000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨48, true, (161431/500000)⟩, ⟨14, true, (166137/500000)⟩, ⟨37, true, (292761/1000000)⟩, ⟨25, true, (1159/3125)⟩, ⟨579, true, (13027/100000)⟩, ⟨356, true, (167623/1000000)⟩, ⟨27, true, (2311/12500)⟩, ⟨247, false, (23751/50000)⟩, ⟨146, false, (278471/500000)⟩, ⟨16, true, (151087/1000000)⟩, ⟨479, true, (1437/12500)⟩, ⟨347, true, (24701/100000)⟩, ⟨236, true, (64673/500000)⟩, ⟨36, true, (20993/200000)⟩, ⟨568, true, (48951/250000)⟩, ⟨179, true, (121939/1000000)⟩, ⟨169, true, (22547/125000)⟩, ⟨468, true, (68431/500000)⟩, ⟨137, true, (290581/1000000)⟩, ⟨125, true, (232831/500000)⟩, ⟨247, true, (144683/500000)⟩, ⟨245, true, (330761/1000000)⟩, ⟨56, true, (70199/250000)⟩, ⟨279, true, (97799/500000)⟩, ⟨357, true, (82183/500000)⟩, ⟨467, true, (51683/500000)⟩, ⟨269, true, (213271/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 30, 33, 36, 37, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [12, 55, 50], ⟨237, true, (157673/500000)⟩⟩, ⟨.polynomial 69, [13, 27, 50], ⟨239, true, (435617/1000000)⟩⟩, ⟨.polynomial 73, [58, 25, 6], ⟨259, true, (104717/250000)⟩⟩, ⟨.polynomial 47, [14, 51, 13], ⟨349, true, (45497/100000)⟩⟩, ⟨.polynomial 48, [28, 52, 8], ⟨359, true, (96909/250000)⟩⟩, ⟨.polynomial 49, [56, 54, 21], ⟨139, true, (45797/125000)⟩⟩, ⟨.polynomial 50, [31, 16, 47], ⟨469, true, (155663/500000)⟩⟩, ⟨.polynomial 51, [49, 11, 48], ⟨569, true, (31627/100000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (31627/100000)⟩, ⟨469, true, (155663/500000)⟩, ⟨139, true, (45797/125000)⟩, ⟨359, true, (96909/250000)⟩, ⟨349, true, (45497/100000)⟩, ⟨259, true, (104717/250000)⟩, ⟨239, true, (435617/1000000)⟩, ⟨237, true, (157673/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 13, [62, 51, 2, 55, 38], ⟨149, true, (62631/500000)⟩⟩, ⟨.polynomial 53, [68, 23, 66, 26, 38], ⟨268, true, (7069/62500)⟩⟩, ⟨.polynomial 54, [69, 2, 67, 3, 39], ⟨269, true, (213379/1000000)⟩⟩, ⟨.polynomial 56, [54, 24, 5, 33, 6, 20, 41], ⟨69, true, (195329/1000000)⟩⟩, ⟨.polynomial 70, [25, 68, 62, 15, 14, 69, 48], ⟨67, true, (5933/62500)⟩⟩, ⟨.polynomial 57, [64, 69, 63, 32, 31, 70, 49], ⟨167, true, (13111/125000)⟩⟩, ⟨.polynomial 20, [35, 63, 71, 10, 73, 9, 49], ⟨456, true, (3623/25000)⟩⟩, ⟨.polynomial 58, [75, 63, 59, 13, 35, 9, 46], ⟨127, true, (10227/40000)⟩⟩]
def state37 : List Endpoint := [⟨127, true, (10227/40000)⟩, ⟨456, true, (3623/25000)⟩, ⟨167, true, (13111/125000)⟩, ⟨67, true, (5933/62500)⟩, ⟨69, true, (195329/1000000)⟩, ⟨269, true, (213379/1000000)⟩, ⟨268, true, (7069/62500)⟩, ⟨149, true, (62631/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [75, 64, 71, 12, 36, 65, 51], ⟨467, true, (103417/1000000)⟩⟩, ⟨.polynomial 71, [22, 61, 59, 71, 67, 64, 25], ⟨357, true, (329/2000)⟩⟩, ⟨.polynomial 74, [39, 33, 63, 2, 15, 62, 51], ⟨157, true, (117587/1000000)⟩⟩, ⟨.polynomial 60, [46, 7, 83, 68, 47, 11, 58], ⟨689, true, (32679/250000)⟩⟩, ⟨.polynomial 61, [41, 61, 77, 30, 79, 24, 49], ⟨279, true, (97917/500000)⟩⟩, ⟨.polynomial 63, [60, 86, 3], ⟨37, false, (123799/200000)⟩⟩, ⟨.polynomial 26, [35, 9, 72], ⟨37, true, (292893/1000000)⟩⟩, ⟨.polynomial 72, [88, 10, 65], ⟨56, true, (8779/31250)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (8779/31250)⟩, ⟨37, true, (292893/1000000)⟩, ⟨37, false, (123799/200000)⟩, ⟨279, true, (97917/500000)⟩, ⟨689, true, (32679/250000)⟩, ⟨157, true, (117587/1000000)⟩, ⟨357, true, (329/2000)⟩, ⟨467, true, (103417/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [36, 13, 73], ⟨239, true, (17429/40000)⟩⟩, ⟨.polynomial 28, [84, 82, 10], ⟨245, true, (8273/25000)⟩⟩, ⟨.polynomial 31, [85, 81, 9], ⟨247, true, (289417/1000000)⟩⟩, ⟨.polynomial 75, [83, 11, 8], ⟨125, true, (233131/500000)⟩⟩, ⟨.polynomial 32, [85, 18, 42], ⟨258, true, (100477/250000)⟩⟩, ⟨.polynomial 34, [80, 79, 15], ⟨137, true, (36361/125000)⟩⟩, ⟨.polynomial 66, [13, 40, 71], ⟨469, true, (311377/1000000)⟩⟩, ⟨.polynomial 38, [30, 38], ⟨234, true, (84459/500000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (84459/500000)⟩, ⟨469, true, (311377/1000000)⟩, ⟨137, true, (36361/125000)⟩, ⟨258, true, (100477/250000)⟩, ⟨125, true, (233131/500000)⟩, ⟨247, true, (289417/1000000)⟩, ⟨245, true, (8273/25000)⟩, ⟨239, true, (17429/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 76, [0], ⟨123, true, (84459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 89, 98, 39, 97, 4], ⟨578, true, (147709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 39, 10, 47, 34, 87, 80], ⟨468, true, (136959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 40, 11, 48, 98, 29, 78], ⟨169, true, (9031/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 18, 101, 13, 99, 30, 79], ⟨179, true, (61003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 87, 24, 50, 101, 64, 3], ⟨568, true, (24479/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [76, 0, 100, 14, 106, 66], ⟨36, true, (5249/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 19, 27, 101, 109, 100, 14], ⟨236, true, (32341/250000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (32341/250000)⟩, ⟨36, true, (5249/50000)⟩, ⟨568, true, (24479/125000)⟩, ⟨179, true, (61003/500000)⟩, ⟨169, true, (9031/50000)⟩, ⟨468, true, (136959/1000000)⟩, ⟨578, true, (147709/1000000)⟩, ⟨123, true, (84459/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨236, true, (32341/250000)⟩, ⟨36, true, (5249/50000)⟩, ⟨568, true, (24479/125000)⟩, ⟨179, true, (61003/500000)⟩, ⟨169, true, (9031/50000)⟩, ⟨468, true, (136959/1000000)⟩, ⟨123, true, (84459/500000)⟩, ⟨234, true, (84459/500000)⟩, ⟨469, true, (311377/1000000)⟩, ⟨137, true, (36361/125000)⟩, ⟨125, true, (233131/500000)⟩, ⟨247, true, (289417/1000000)⟩, ⟨245, true, (8273/25000)⟩, ⟨56, true, (8779/31250)⟩, ⟨279, true, (97917/500000)⟩, ⟨157, true, (117587/1000000)⟩, ⟨357, true, (329/2000)⟩, ⟨467, true, (103417/1000000)⟩, ⟨127, true, (10227/40000)⟩, ⟨167, true, (13111/125000)⟩, ⟨67, true, (5933/62500)⟩, ⟨269, true, (213379/1000000)⟩, ⟨149, true, (62631/500000)⟩, ⟨569, true, (31627/100000)⟩, ⟨14, true, (166137/500000)⟩, ⟨25, true, (1159/3125)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 19, 21, 22, 23, 24, 26, 27, 29, 31, 32, 41, 43, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [33, 43, 18, 11, 7, 53], ⟨347, true, (6177/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [34, 44, 19, 12, 7, 32], ⟨137, false, (95231/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [35, 45, 20, 13, 59, 24], ⟨479, true, (114997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [35, 11, 24, 61, 71, 27, 65], ⟨16, true, (121/800)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 12, 25, 62, 37, 26], ⟨146, false, (22273/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 2, 19, 16, 73, 29, 67], ⟨17, true, (7323/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [37, 49, 15, 5, 13, 39], ⟨247, false, (118671/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 22, 16, 23, 76, 32, 75], ⟨27, true, (185221/1000000)⟩⟩]
def state41 : List Endpoint := [⟨27, true, (185221/1000000)⟩, ⟨247, false, (118671/250000)⟩, ⟨17, true, (7323/50000)⟩, ⟨146, false, (22273/40000)⟩, ⟨16, true, (121/800)⟩, ⟨479, true, (114997/1000000)⟩, ⟨137, false, (95231/200000)⟩, ⟨347, true, (6177/25000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 27, 57, 58, 59, 24], ⟨356, true, (167677/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 28, 26, 52, 53, 51, 32], ⟨579, true, (13029/100000)⟩⟩, ⟨.polynomial 67, [2, 74, 65], ⟨25, true, (371221/1000000)⟩⟩, ⟨.polynomial 68, [12, 31, 60], ⟨37, true, (73227/250000)⟩⟩, ⟨.polynomial 41, [77, 6, 55], ⟨14, true, (16623/50000)⟩⟩, ⟨.polynomial 42, [79, 74, 18], ⟨48, true, (322959/1000000)⟩⟩, ⟨.polynomial 44, [14, 68, 63], ⟨237, true, (78841/250000)⟩⟩, ⟨.polynomial 69, [15, 36, 63], ⟨239, true, (435743/1000000)⟩⟩]
def state42 : List Endpoint := [⟨239, true, (435743/1000000)⟩, ⟨237, true, (78841/250000)⟩, ⟨48, true, (322959/1000000)⟩, ⟨14, true, (16623/50000)⟩, ⟨37, true, (73227/250000)⟩, ⟨25, true, (371221/1000000)⟩, ⟨579, true, (13029/100000)⟩, ⟨356, true, (167677/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [71, 30, 6], ⟨259, true, (104781/250000)⟩⟩, ⟨.polynomial 47, [16, 64, 14], ⟨349, true, (455077/1000000)⟩⟩, ⟨.polynomial 48, [34, 65, 8], ⟨359, true, (38779/100000)⟩⟩, ⟨.polynomial 49, [69, 67, 23], ⟨139, true, (18331/50000)⟩⟩, ⟨.polynomial 50, [37, 17, 60], ⟨469, true, (155707/500000)⟩⟩, ⟨.polynomial 51, [62, 11, 61], ⟨569, true, (31629/100000)⟩⟩, ⟨.polynomial 13, [75, 64, 2, 68, 51], ⟨149, true, (7831/62500)⟩⟩, ⟨.polynomial 53, [81, 25, 79, 28, 51], ⟨268, true, (113147/1000000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (113147/1000000)⟩, ⟨149, true, (7831/62500)⟩, ⟨569, true, (31629/100000)⟩, ⟨469, true, (155707/500000)⟩, ⟨139, true, (18331/50000)⟩, ⟨359, true, (38779/100000)⟩, ⟨349, true, (455077/1000000)⟩, ⟨259, true, (104781/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [82, 2, 80, 3, 52], ⟨269, true, (26677/125000)⟩⟩, ⟨.polynomial 56, [67, 26, 5, 38, 6, 21, 54], ⟨69, true, (195563/1000000)⟩⟩, ⟨.polynomial 70, [27, 81, 75, 15, 14, 82, 61], ⟨67, true, (94991/1000000)⟩⟩, ⟨.polynomial 57, [77, 82, 76, 37, 36, 83, 62], ⟨167, true, (21/200)⟩⟩, ⟨.polynomial 20, [40, 76, 84, 10, 86, 9, 62], ⟨456, true, (36243/250000)⟩⟩, ⟨.polynomial 58, [88, 76, 72, 13, 40, 9, 59], ⟨127, true, (255797/1000000)⟩⟩, ⟨.polynomial 59, [88, 77, 84, 12, 41, 78, 64], ⟨467, true, (103437/1000000)⟩⟩, ⟨.polynomial 71, [22, 74, 72, 84, 80, 77, 26], ⟨357, true, (164543/1000000)⟩⟩]
def state44 : List Endpoint := [⟨357, true, (164543/1000000)⟩, ⟨467, true, (103437/1000000)⟩, ⟨127, true, (255797/1000000)⟩, ⟨456, true, (36243/250000)⟩, ⟨167, true, (21/200)⟩, ⟨67, true, (94991/1000000)⟩, ⟨69, true, (195563/1000000)⟩, ⟨269, true, (26677/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨357, true, (164543/1000000)⟩, ⟨467, true, (103437/1000000)⟩, ⟨127, true, (255797/1000000)⟩, ⟨456, true, (36243/250000)⟩, ⟨167, true, (21/200)⟩, ⟨67, true, (94991/1000000)⟩, ⟨69, true, (195563/1000000)⟩, ⟨269, true, (26677/125000)⟩, ⟨268, true, (113147/1000000)⟩, ⟨149, true, (7831/62500)⟩, ⟨569, true, (31629/100000)⟩, ⟨139, true, (18331/50000)⟩, ⟨259, true, (104781/250000)⟩, ⟨237, true, (78841/250000)⟩, ⟨48, true, (322959/1000000)⟩, ⟨14, true, (16623/50000)⟩, ⟨25, true, (371221/1000000)⟩, ⟨579, true, (13029/100000)⟩, ⟨356, true, (167677/1000000)⟩, ⟨27, true, (185221/1000000)⟩, ⟨247, false, (118671/250000)⟩, ⟨479, true, (114997/1000000)⟩, ⟨236, true, (32341/250000)⟩, ⟨36, true, (5249/50000)⟩, ⟨568, true, (24479/125000)⟩, ⟨179, true, (61003/500000)⟩, ⟨245, true, (8273/25000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32, 33, 34, 35, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [26, 25, 45, 2, 12, 44, 33], ⟨157, true, (4707/40000)⟩⟩, ⟨.polynomial 60, [28, 7, 65, 50, 29, 11, 40], ⟨689, true, (16343/125000)⟩⟩, ⟨.polynomial 61, [28, 43, 59, 23, 61, 19, 31], ⟨279, true, (195907/1000000)⟩⟩, ⟨.polynomial 63, [42, 68, 3], ⟨37, false, (77369/125000)⟩⟩, ⟨.polynomial 26, [27, 9, 54], ⟨37, true, (292971/1000000)⟩⟩, ⟨.polynomial 72, [70, 10, 47], ⟨56, true, (280991/1000000)⟩⟩, ⟨.polynomial 65, [28, 13, 55], ⟨239, true, (21789/50000)⟩⟩, ⟨.polynomial 28, [66, 64, 10], ⟨245, true, (82743/250000)⟩⟩]
def state45 : List Endpoint := [⟨245, true, (82743/250000)⟩, ⟨239, true, (21789/50000)⟩, ⟨56, true, (280991/1000000)⟩, ⟨37, true, (292971/1000000)⟩, ⟨37, false, (77369/125000)⟩, ⟨279, true, (195907/1000000)⟩, ⟨689, true, (16343/125000)⟩, ⟨157, true, (4707/40000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [67, 63, 9], ⟨247, true, (289437/1000000)⟩⟩, ⟨.polynomial 75, [65, 11, 8], ⟨125, true, (58309/125000)⟩⟩, ⟨.polynomial 32, [67, 18, 34], ⟨258, true, (401979/1000000)⟩⟩, ⟨.polynomial 34, [62, 61, 15], ⟨137, true, (291/1000)⟩⟩, ⟨.polynomial 66, [13, 33, 53], ⟨469, true, (155717/500000)⟩⟩, ⟨.polynomial 38, [26, 33], ⟨234, true, (169031/1000000)⟩⟩, ⟨.polynomial 76, [0], ⟨123, true, (169031/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 71, 80, 34, 79, 4], ⟨578, true, (73859/500000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (73859/500000)⟩, ⟨123, true, (169031/1000000)⟩, ⟨234, true, (169031/1000000)⟩, ⟨469, true, (155717/500000)⟩, ⟨137, true, (291/1000)⟩, ⟨258, true, (401979/1000000)⟩, ⟨125, true, (58309/125000)⟩, ⟨247, true, (289437/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 34, 10, 39, 30, 69, 62], ⟨468, true, (4281/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 35, 11, 40, 80, 28, 60], ⟨169, true, (90359/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 18, 83, 13, 81, 29, 61], ⟨179, true, (7627/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 69, 24, 42, 83, 46, 3], ⟨568, true, (97921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [58, 0, 82, 14, 87, 48], ⟨36, true, (104987/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 19, 27, 83, 90, 82, 14], ⟨236, true, (12937/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 66, 24, 13, 8, 76], ⟨347, true, (61777/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [57, 67, 25, 14, 8, 55], ⟨137, false, (476123/1000000)⟩⟩]
def state47 : List Endpoint := [⟨137, false, (476123/1000000)⟩, ⟨347, true, (61777/250000)⟩, ⟨236, true, (12937/100000)⟩, ⟨36, true, (104987/1000000)⟩, ⟨568, true, (97921/500000)⟩, ⟨179, true, (7627/62500)⟩, ⟨169, true, (90359/500000)⟩, ⟨468, true, (4281/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 68, 26, 15, 82, 33], ⟨479, true, (115011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [58, 12, 32, 84, 93, 40, 88], ⟨16, true, (30261/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 13, 33, 85, 60, 35], ⟨146, false, (34799/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 2, 24, 18, 95, 42, 90], ⟨17, true, (73261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [60, 72, 16, 5, 14, 62], ⟨247, false, (1483/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 28, 17, 29, 98, 45, 97], ⟨27, true, (18537/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 34, 80, 81, 82, 30], ⟨356, true, (167697/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 35, 32, 75, 76, 74, 41], ⟨579, true, (16287/125000)⟩⟩]
def state48 : List Endpoint := [⟨579, true, (16287/125000)⟩, ⟨356, true, (167697/1000000)⟩, ⟨27, true, (18537/100000)⟩, ⟨247, false, (1483/3125)⟩, ⟨17, true, (73261/500000)⟩, ⟨146, false, (34799/62500)⟩, ⟨16, true, (30261/200000)⟩, ⟨479, true, (115011/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨579, true, (16287/125000)⟩, ⟨356, true, (167697/1000000)⟩, ⟨27, true, (18537/100000)⟩, ⟨247, false, (1483/3125)⟩, ⟨17, true, (73261/500000)⟩, ⟨146, false, (34799/62500)⟩, ⟨16, true, (30261/200000)⟩, ⟨479, true, (115011/1000000)⟩, ⟨347, true, (61777/250000)⟩, ⟨236, true, (12937/100000)⟩, ⟨36, true, (104987/1000000)⟩, ⟨568, true, (97921/500000)⟩, ⟨179, true, (7627/62500)⟩, ⟨169, true, (90359/500000)⟩, ⟨468, true, (4281/31250)⟩, ⟨137, true, (291/1000)⟩, ⟨125, true, (58309/125000)⟩, ⟨247, true, (289437/1000000)⟩, ⟨245, true, (82743/250000)⟩, ⟨56, true, (280991/1000000)⟩, ⟨279, true, (195907/1000000)⟩, ⟨357, true, (164543/1000000)⟩, ⟨467, true, (103437/1000000)⟩, ⟨67, true, (94991/1000000)⟩, ⟨269, true, (26677/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 20, 22, 23, 24, 26, 29, 32, 33, 37, 39, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [2, 61, 52], ⟨25, true, (37137/100000)⟩⟩, ⟨.polynomial 68, [11, 24, 47], ⟨37, true, (146489/500000)⟩⟩, ⟨.polynomial 41, [64, 6, 43], ⟨14, true, (166261/500000)⟩⟩, ⟨.polynomial 44, [12, 54, 49], ⟨237, true, (31537/100000)⟩⟩, ⟨.polynomial 69, [13, 28, 49], ⟨239, true, (217893/500000)⟩⟩, ⟨.polynomial 73, [57, 25, 5], ⟨259, true, (419203/1000000)⟩⟩, ⟨.polynomial 47, [14, 50, 13], ⟨349, true, (455119/1000000)⟩⟩, ⟨.polynomial 48, [28, 51, 7], ⟨359, true, (387839/1000000)⟩⟩]
def state49 : List Endpoint := [⟨359, true, (387839/1000000)⟩, ⟨349, true, (455119/1000000)⟩, ⟨259, true, (419203/1000000)⟩, ⟨239, true, (217893/500000)⟩, ⟨237, true, (31537/100000)⟩, ⟨14, true, (166261/500000)⟩, ⟨37, true, (146489/500000)⟩, ⟨25, true, (37137/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 49, [55, 53, 21], ⟨139, true, (183359/500000)⟩⟩, ⟨.polynomial 50, [31, 16, 47], ⟨469, true, (38931/125000)⟩⟩, ⟨.polynomial 51, [49, 10, 48], ⟨569, true, (39537/125000)⟩⟩, ⟨.polynomial 13, [61, 51, 2, 54, 39], ⟨149, true, (12531/100000)⟩⟩, ⟨.polynomial 53, [67, 23, 65, 26, 39], ⟨268, true, (56581/500000)⟩⟩, ⟨.polynomial 54, [68, 2, 66, 3, 40], ⟨269, true, (21343/100000)⟩⟩, ⟨.polynomial 56, [54, 24, 5, 33, 6, 20, 42], ⟨69, true, (97827/500000)⟩⟩, ⟨.polynomial 70, [25, 67, 61, 14, 13, 68, 48], ⟨67, true, (47509/500000)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (47509/500000)⟩, ⟨69, true, (97827/500000)⟩, ⟨269, true, (21343/100000)⟩, ⟨268, true, (56581/500000)⟩, ⟨149, true, (12531/100000)⟩, ⟨569, true, (39537/125000)⟩, ⟨469, true, (38931/125000)⟩, ⟨139, true, (183359/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [63, 68, 62, 32, 31, 69, 49], ⟨167, true, (1313/12500)⟩⟩, ⟨.polynomial 20, [35, 62, 70, 10, 72, 9, 49], ⟨456, true, (144989/1000000)⟩⟩, ⟨.polynomial 58, [74, 62, 59, 13, 35, 9, 47], ⟨127, true, (127923/500000)⟩⟩, ⟨.polynomial 59, [74, 63, 70, 12, 36, 64, 51], ⟨467, true, (25861/250000)⟩⟩, ⟨.polynomial 71, [21, 61, 59, 70, 66, 63, 25], ⟨357, true, (164559/1000000)⟩⟩, ⟨.polynomial 74, [39, 33, 63, 2, 15, 62, 51], ⟨157, true, (58853/500000)⟩⟩, ⟨.polynomial 60, [47, 7, 82, 67, 48, 11, 58], ⟨689, true, (26151/200000)⟩⟩, ⟨.polynomial 61, [41, 61, 76, 30, 78, 23, 50], ⟨279, true, (48983/250000)⟩⟩]
def state51 : List Endpoint := [⟨279, true, (48983/250000)⟩, ⟨689, true, (26151/200000)⟩, ⟨157, true, (58853/500000)⟩, ⟨357, true, (164559/1000000)⟩, ⟨467, true, (25861/250000)⟩, ⟨127, true, (127923/500000)⟩, ⟨456, true, (144989/1000000)⟩, ⟨167, true, (1313/12500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 63, [60, 85, 3], ⟨37, false, (77367/125000)⟩⟩, ⟨.polynomial 72, [86, 9, 64], ⟨56, true, (140509/500000)⟩⟩, ⟨.polynomial 65, [35, 12, 71], ⟨239, true, (2179/5000)⟩⟩, ⟨.polynomial 28, [82, 80, 9], ⟨245, true, (330989/1000000)⟩⟩, ⟨.polynomial 31, [83, 79, 8], ⟨247, true, (72361/250000)⟩⟩, ⟨.polynomial 75, [81, 10, 7], ⟨125, true, (58319/125000)⟩⟩, ⟨.polynomial 32, [83, 17, 41], ⟨258, true, (100501/250000)⟩⟩, ⟨.polynomial 34, [78, 77, 14], ⟨137, true, (1819/6250)⟩⟩]
def state52 : List Endpoint := [⟨137, true, (1819/6250)⟩, ⟨258, true, (100501/250000)⟩, ⟨125, true, (58319/125000)⟩, ⟨247, true, (72361/250000)⟩, ⟨245, true, (330989/1000000)⟩, ⟨239, true, (2179/5000)⟩, ⟨56, true, (140509/500000)⟩, ⟨37, false, (77367/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 66, [12, 39, 70], ⟨469, true, (62291/200000)⟩⟩, ⟨.polynomial 38, [29, 36], ⟨234, true, (10567/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 86, 95, 36, 94, 3], ⟨578, true, (73861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 36, 9, 45, 94, 26, 75], ⟨169, true, (90379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [11, 82, 20, 46, 96, 61, 1], ⟨568, true, (97923/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [72, 0, 95, 11, 100, 63], ⟨36, true, (10499/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 15, 23, 96, 103, 95, 11], ⟨236, true, (32343/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [70, 80, 20, 10, 5, 89], ⟨347, true, (123559/500000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (123559/500000)⟩, ⟨236, true, (32343/250000)⟩, ⟨36, true, (10499/100000)⟩, ⟨568, true, (97923/500000)⟩, ⟨169, true, (90379/500000)⟩, ⟨578, true, (73861/500000)⟩, ⟨234, true, (10567/62500)⟩, ⟨469, true, (62291/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, true, (123559/500000)⟩, ⟨236, true, (32343/250000)⟩, ⟨36, true, (10499/100000)⟩, ⟨169, true, (90379/500000)⟩, ⟨469, true, (62291/200000)⟩, ⟨137, true, (1819/6250)⟩, ⟨125, true, (58319/125000)⟩, ⟨247, true, (72361/250000)⟩, ⟨245, true, (330989/1000000)⟩, ⟨56, true, (140509/500000)⟩, ⟨279, true, (48983/250000)⟩, ⟨357, true, (164559/1000000)⟩, ⟨467, true, (25861/250000)⟩, ⟨127, true, (127923/500000)⟩, ⟨167, true, (1313/12500)⟩, ⟨269, true, (21343/100000)⟩, ⟨149, true, (12531/100000)⟩, ⟨569, true, (39537/125000)⟩, ⟨14, true, (166261/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 4, 7, 8, 10, 11, 12, 14, 16, 19, 20, 21, 23, 26, 28, 29, 37, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [25, 33, 13, 7, 46, 16], ⟨479, true, (115017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [25, 5, 16, 48, 55, 19, 52], ⟨16, true, (37831/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [26, 6, 17, 49, 27, 18], ⟨146, false, (556769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [27, 2, 13, 10, 57, 21, 54], ⟨17, true, (73271/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 18, 16, 37, 38, 36, 21], ⟨579, true, (65149/500000)⟩⟩, ⟨.polynomial 41, [58, 1, 38], ⟨14, true, (166271/500000)⟩⟩, ⟨.polynomial 69, [7, 21, 43], ⟨239, true, (217901/500000)⟩⟩, ⟨.polynomial 47, [7, 43, 6], ⟨349, true, (91027/200000)⟩⟩]
def state54 : List Endpoint := [⟨349, true, (91027/200000)⟩, ⟨239, true, (217901/500000)⟩, ⟨14, true, (166271/500000)⟩, ⟨579, true, (65149/500000)⟩, ⟨17, true, (73271/500000)⟩, ⟨146, false, (556769/1000000)⟩, ⟨16, true, (37831/250000)⟩, ⟨479, true, (115017/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [19, 44, 3], ⟨359, true, (387857/1000000)⟩⟩, ⟨.polynomial 49, [48, 46, 12], ⟨139, true, (183379/500000)⟩⟩, ⟨.polynomial 50, [22, 9, 40], ⟨469, true, (311461/1000000)⟩⟩, ⟨.polynomial 51, [42, 6, 41], ⟨569, true, (158149/500000)⟩⟩, ⟨.polynomial 13, [54, 44, 2, 47, 34], ⟨149, true, (31329/250000)⟩⟩, ⟨.polynomial 54, [60, 1, 58, 2, 34], ⟨269, true, (42687/200000)⟩⟩, ⟨.polynomial 56, [46, 16, 4, 23, 5, 12, 36], ⟨69, true, (19569/100000)⟩⟩, ⟨.polynomial 57, [54, 59, 53, 21, 20, 60, 42], ⟨167, true, (52527/500000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (52527/500000)⟩, ⟨69, true, (19569/100000)⟩, ⟨269, true, (42687/200000)⟩, ⟨149, true, (31329/250000)⟩, ⟨569, true, (158149/500000)⟩, ⟨469, true, (311461/1000000)⟩, ⟨139, true, (183379/500000)⟩, ⟨359, true, (387857/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 20, [24, 53, 61, 8, 63, 7, 42], ⟨456, true, (28999/200000)⟩⟩, ⟨.polynomial 58, [65, 53, 50, 10, 24, 7, 40], ⟨127, true, (31983/125000)⟩⟩, ⟨.polynomial 59, [65, 54, 61, 10, 25, 55, 44], ⟨467, true, (103447/1000000)⟩⟩, ⟨.polynomial 60, [38, 4, 71, 56, 39, 7, 48], ⟨689, true, (130759/1000000)⟩⟩, ⟨.polynomial 61, [28, 50, 65, 19, 67, 15, 41], ⟨279, true, (9797/50000)⟩⟩, ⟨.polynomial 65, [22, 7, 58], ⟨239, true, (435807/1000000)⟩⟩, ⟨.polynomial 28, [69, 67, 5], ⟨245, true, (66199/200000)⟩⟩, ⟨.polynomial 31, [70, 66, 4], ⟨247, true, (289447/1000000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (289447/1000000)⟩, ⟨245, true, (66199/200000)⟩, ⟨239, true, (435807/1000000)⟩, ⟨279, true, (9797/50000)⟩, ⟨689, true, (130759/1000000)⟩, ⟨467, true, (103447/1000000)⟩, ⟨127, true, (31983/125000)⟩, ⟨456, true, (28999/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨247, true, (289447/1000000)⟩, ⟨245, true, (66199/200000)⟩, ⟨239, true, (435807/1000000)⟩, ⟨279, true, (9797/50000)⟩, ⟨689, true, (130759/1000000)⟩, ⟨467, true, (103447/1000000)⟩, ⟨127, true, (31983/125000)⟩, ⟨167, true, (52527/500000)⟩, ⟨69, true, (19569/100000)⟩, ⟨269, true, (42687/200000)⟩, ⟨149, true, (31329/250000)⟩, ⟨569, true, (158149/500000)⟩, ⟨14, true, (166271/500000)⟩, ⟨479, true, (115017/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 18, 23, 45, 48, 49, 52, 54, 55, 56, 57, 58, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [5, 13, 18], ⟨469, true, (38933/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [18, 5, 9, 34, 39, 33, 3], ⟨236, true, (129373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [18, 23, 8, 2, 31, 12], ⟨479, true, (115019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [18, 2, 12, 33, 19, 13], ⟨146, false, (556763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [19, 1, 7, 4, 41, 16, 38], ⟨17, true, (146549/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 12, 10, 26, 27, 25, 16], ⟨579, true, (130299/1000000)⟩⟩, ⟨.polynomial 41, [42, 1, 27], ⟨14, true, (332549/1000000)⟩⟩, ⟨.polynomial 50, [12, 4, 25], ⟨469, true, (155733/500000)⟩⟩]
def state57 : List Endpoint := [⟨469, true, (155733/500000)⟩, ⟨14, true, (332549/1000000)⟩, ⟨579, true, (130299/1000000)⟩, ⟨17, true, (146549/1000000)⟩, ⟨146, false, (556763/1000000)⟩, ⟨479, true, (115019/1000000)⟩, ⟨236, true, (129373/1000000)⟩, ⟨469, true, (38933/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 51, [27, 2, 26], ⟨569, true, (316299/1000000)⟩⟩, ⟨.polynomial 54, [39, 0, 37, 1, 23], ⟨269, true, (213437/1000000)⟩⟩, ⟨.polynomial 61, [11, 28, 38, 7, 40, 4, 24], ⟨279, true, (195943/1000000)⟩⟩, ⟨.polynomial 65, [9, 1, 34], ⟨239, true, (43581/100000)⟩⟩, ⟨.polynomial 77, [39, 1, 6], ⟨259, true, (209621/500000)⟩⟩]
def state58 : List Endpoint := [⟨259, true, (209621/500000)⟩, ⟨239, true, (43581/100000)⟩, ⟨279, true, (195943/1000000)⟩, ⟨269, true, (213437/1000000)⟩, ⟨569, true, (316299/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-332549/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-43581/100000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-209621/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-213437/1000000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-195943/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (332549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((332549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (43581/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((43581/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (209621/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((209621/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (213437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((213437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (195943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((195943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(271973/500000)), ((31/251),(88137/200000)), ((111863/200000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((168471/500000),(692279/1000000)), ((43301/200000),(134121/250000)), ((39931/125000),(34457/50000)), ((115879/250000),(156699/200000)), ((181879/250000),1), ((31/251),(227593/500000)), ((31/251),(227593/500000)), ((743757/1000000),1)]

def box0 : Box := [((31/251),(271973/500000)), ((31/251),(88137/200000)), ((111863/200000),(220/251)), ((268021/500000),(220/251)), ((542747/1000000),(220/251)), ((137553/250000),(220/251)), ((332851/1000000),(354089/500000)), ((43301/200000),(134121/250000)), ((62437/200000),(348469/500000)), ((115879/250000),(156699/200000)), ((181879/250000),1), ((31/251),(463951/1000000)), ((31/251),(457253/1000000)), ((743757/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(271973/500000)⟩, ⟨1,1,false,(88137/200000)⟩, ⟨1,2,true,(111863/200000)⟩, ⟨2,13,true,(743757/1000000)⟩, ⟨3,5,true,(137553/250000)⟩, ⟨4,4,true,(542747/1000000)⟩, ⟨4,12,false,(457253/1000000)⟩, ⟨5,10,true,(181879/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmpm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(271973/500000)), ((31/251),(88137/200000)), ((111863/200000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((168471/500000),(692727/1000000)), ((43301/200000),(134121/250000)), ((39931/125000),(34457/50000)), ((115879/250000),(156699/200000)), ((181879/250000),1), ((31/251),(227593/500000)), ((31/251),(457253/1000000)), ((743757/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(137553/250000)⟩, ⟨7,4,true,(272407/500000)⟩, ⟨8,6,true,(168471/500000)⟩, ⟨9,8,true,(39931/125000)⟩, ⟨10,6,false,(692727/1000000)⟩, ⟨11,8,false,(34457/50000)⟩, ⟨12,4,true,(137553/250000)⟩, ⟨13,11,false,(227593/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,12,false,(227593/500000)⟩, ⟨10,6,false,(692279/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  exact coordinate_bounds p hbox hs hstate58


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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmm
