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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmpmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2655502431/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4304663279/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7116923679/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((404509513/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-138461/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-63508418569/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3251296053/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (12865678599/15625000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨237, false, (294662386669/500000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨235, false, (376187/500000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨45, false, (16520856549/25000000000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (44194749809/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (12865678599/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12865678599/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12837702983/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12837702983/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (175223807283/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((175223807283/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (82850184839/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((82850184839/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (165005547169/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((165005547169/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (825056649817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825056649817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17526757053/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17526757053/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (294662386669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((294662386669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329689910613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329689910613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2574247641/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2574247641/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (1749722927/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((1749722927/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (16520856549/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((16520856549/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1903438731/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1903438731/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1614193617/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1614193617/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (241349988407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((241349988407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (82620987653/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((82620987653/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (296356781441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-296356781441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (4954537663/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4954537663/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267280114099/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267280114099/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (106037/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106037/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1939/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1939/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (106037/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-106037/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2736671637/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2736671637/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (44194749809/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-44194749809/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [69, 45, 67, 47, 4], ⟨24, true, (209859/1000000)⟩⟩, ⟨.polynomial 1, [66, 40, 63, 42, 20], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 2, [68, 39, 65, 42, 19], ⟨346, true, (31161/250000)⟩⟩, ⟨.polynomial 3, [67, 42, 65, 43, 22], ⟨138, true, (1683/8000)⟩⟩, ⟨.polynomial 4, [69, 41, 67, 42, 21], ⟨356, true, (86639/500000)⟩⟩, ⟨.polynomial 5, [70, 49, 61, 57, 26], ⟨357, true, (136903/1000000)⟩⟩, ⟨.polynomial 6, [70, 30, 60, 44, 19], ⟨139, true, (57373/500000)⟩⟩, ⟨.polynomial 7, [54, 70, 37, 78, 53, 71, 26], ⟨126, true, (2449/20000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (2449/20000)⟩, ⟨139, true, (57373/500000)⟩, ⟨357, true, (136903/1000000)⟩, ⟨356, true, (86639/500000)⟩, ⟨138, true, (1683/8000)⟩, ⟨346, true, (31161/250000)⟩, ⟨358, true, (59993/500000)⟩, ⟨24, true, (209859/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 54, 45, 7, 71, 55, 19], ⟨16, true, (2247/15625)⟩⟩, ⟨.polynomial 9, [50, 77, 69, 60, 74, 55, 28], ⟨256, true, (123453/1000000)⟩⟩, ⟨.polynomial 10, [9, 5, 56, 75, 78, 51, 20], ⟨46, true, (9341/62500)⟩⟩, ⟨.polynomial 11, [57, 7, 53, 51, 56, 48, 20], ⟨468, true, (719/5000)⟩⟩, ⟨.polynomial 12, [82, 47, 56, 73, 68, 61, 13], ⟨27, true, (5173/50000)⟩⟩, ⟨.polynomial 13, [78, 35, 11, 68, 75, 39, 25], ⟨137, true, (116187/1000000)⟩⟩, ⟨.polynomial 14, [55, 67, 74, 50, 79, 2, 33], ⟨568, true, (16611/100000)⟩⟩, ⟨.polynomial 15, [2, 71, 59], ⟨25, true, (14473/50000)⟩⟩]
def state1 : List Endpoint := [⟨25, true, (14473/50000)⟩, ⟨568, true, (16611/100000)⟩, ⟨137, true, (116187/1000000)⟩, ⟨27, true, (5173/50000)⟩, ⟨468, true, (719/5000)⟩, ⟨46, true, (9341/62500)⟩, ⟨256, true, (123453/1000000)⟩, ⟨16, true, (2247/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [79, 5, 13], ⟨34, true, (3671/10000)⟩⟩, ⟨.polynomial 17, [35, 73, 11], ⟨37, false, (646001/1000000)⟩⟩, ⟨.polynomial 18, [81, 9, 55], ⟨13, true, (20613/62500)⟩⟩, ⟨.polynomial 19, [70, 65, 16], ⟨234, true, (77661/250000)⟩⟩, ⟨.polynomial 20, [71, 10, 15], ⟨235, true, (389731/1000000)⟩⟩, ⟨.polynomial 21, [72, 13, 58], ⟨123, true, (6169/20000)⟩⟩, ⟨.polynomial 22, [68, 64, 10], ⟨248, true, (1649/5000)⟩⟩, ⟨.polynomial 23, [13, 65, 8], ⟨258, true, (382563/1000000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (382563/1000000)⟩, ⟨248, true, (1649/5000)⟩, ⟨123, true, (6169/20000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨234, true, (77661/250000)⟩, ⟨13, true, (20613/62500)⟩, ⟨37, false, (646001/1000000)⟩, ⟨34, true, (3671/10000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 59, 47], ⟨359, true, (322903/1000000)⟩⟩, ⟨.polynomial 25, [90, 41], ⟨58, true, (36343/100000)⟩⟩, ⟨.polynomial 26, [7, 8], ⟨17, true, (121541/1000000)⟩⟩, ⟨.polynomial 27, [5, 35], ⟨127, true, (130759/1000000)⟩⟩, ⟨.polynomial 28, [8], ⟨123, true, (77661/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 73, 85, 16, 94, 8], ⟨357, true, (152483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 74, 86, 17, 4, 6], ⟨578, true, (104963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [51, 73, 84, 99, 90, 78, 59], ⟨146, true, (163697/500000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (163697/500000)⟩, ⟨578, true, (104963/1000000)⟩, ⟨357, true, (152483/1000000)⟩, ⟨123, true, (77661/250000)⟩, ⟨127, true, (130759/1000000)⟩, ⟨17, true, (121541/1000000)⟩, ⟨58, true, (36343/100000)⟩, ⟨359, true, (322903/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 27, 89, 95, 86, 25, 56], ⟨169, true, (49963/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 70, 24, 96, 16, 73], ⟨346, true, (63277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 71, 25, 97, 94, 75, 68], ⟨456, true, (72897/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [50, 68, 91, 93, 103, 81, 25], ⟨267, true, (19457/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [51, 69, 92, 94, 103, 13, 12], ⟨278, true, (300723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 66, 10, 95, 99, 76, 33], ⟨378, true, (65239/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 4, 84, 89, 107, 19, 97], ⟨16, true, (152667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 5, 85, 90, 83, 9, 72], ⟨567, true, (50697/500000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (50697/500000)⟩, ⟨16, true, (152667/1000000)⟩, ⟨378, true, (65239/500000)⟩, ⟨278, true, (300723/1000000)⟩, ⟨267, true, (19457/200000)⟩, ⟨456, true, (72897/500000)⟩, ⟨346, true, (63277/500000)⟩, ⟨169, true, (49963/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (50697/500000)⟩, ⟨16, true, (152667/1000000)⟩, ⟨378, true, (65239/500000)⟩, ⟨278, true, (300723/1000000)⟩, ⟨267, true, (19457/200000)⟩, ⟨456, true, (72897/500000)⟩, ⟨169, true, (49963/500000)⟩, ⟨146, true, (163697/500000)⟩, ⟨578, true, (104963/1000000)⟩, ⟨123, true, (77661/250000)⟩, ⟨127, true, (130759/1000000)⟩, ⟨359, true, (322903/1000000)⟩, ⟨258, true, (382563/1000000)⟩, ⟨248, true, (1649/5000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨234, true, (77661/250000)⟩, ⟨13, true, (20613/62500)⟩, ⟨25, true, (14473/50000)⟩, ⟨137, true, (116187/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨126, true, (2449/20000)⟩, ⟨356, true, (86639/500000)⟩, ⟨358, true, (59993/500000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16, 17, 19, 20, 21, 24, 26, 30, 32, 35, 38, 40, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 93, 94, 96, 98, 99, 100, 102, 103, 105, 107, 108, 109, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [30, 54, 20, 66, 13, 56, 46], ⟨468, true, (19079/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [31, 55, 21, 67, 13, 23, 44], ⟨568, true, (36379/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [32, 56, 22, 68, 5, 4, 43], ⟨678, true, (129257/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 47, 13, 64, 18, 61, 60], ⟨347, true, (190897/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 48, 14, 65, 66, 9, 11], ⟨467, true, (127787/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [33, 49, 15, 66, 18, 54, 51], ⟨478, true, (140657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 53, 24, 2, 17, 54, 48], ⟨579, true, (29351/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [31, 52, 59, 3, 23, 78, 75], ⟨17, true, (70429/500000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (70429/500000)⟩, ⟨579, true, (29351/250000)⟩, ⟨478, true, (140657/1000000)⟩, ⟨467, true, (127787/1000000)⟩, ⟨347, true, (190897/1000000)⟩, ⟨678, true, (129257/1000000)⟩, ⟨568, true, (36379/200000)⟩, ⟨468, true, (19079/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [32, 53, 60, 4, 17, 71, 68], ⟨127, true, (167121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 54, 61, 5, 63, 16, 15], ⟨167, true, (6057/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [33, 51, 18, 54, 27, 88, 86], ⟨27, true, (136197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 52, 19, 55, 32, 65, 64], ⟨367, true, (102067/1000000)⟩⟩, ⟨.polynomial 29, [25, 51], ⟨48, true, (24373/100000)⟩⟩, ⟨.polynomial 30, [88, 48], ⟨58, true, (431951/1000000)⟩⟩, ⟨.polynomial 31, [2, 14], ⟨35, true, (710311/1000000)⟩⟩, ⟨.polynomial 32, [4, 84, 76], ⟨25, true, (322197/1000000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (322197/1000000)⟩, ⟨35, true, (710311/1000000)⟩, ⟨58, true, (431951/1000000)⟩, ⟨48, true, (24373/100000)⟩, ⟨367, true, (102067/1000000)⟩, ⟨27, true, (136197/1000000)⟩, ⟨167, true, (6057/50000)⟩, ⟨127, true, (167121/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [90, 17, 70], ⟨13, true, (338667/1000000)⟩⟩, ⟨.polynomial 34, [87, 9, 64], ⟨14, true, (163429/500000)⟩⟩, ⟨.polynomial 35, [80, 77, 17], ⟨248, true, (42329/125000)⟩⟩, ⟨.polynomial 36, [38, 78, 17], ⟨258, true, (99587/250000)⟩⟩, ⟨.polynomial 37, [24, 79, 17], ⟨278, true, (159771/500000)⟩⟩, ⟨.polynomial 38, [68, 16, 11], ⟨146, true, (341927/1000000)⟩⟩, ⟨.polynomial 39, [69, 16, 63], ⟨148, true, (326657/1000000)⟩⟩, ⟨.polynomial 0, [101, 4, 99, 86, 49], ⟨24, true, (27069/125000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (27069/125000)⟩, ⟨148, true, (326657/1000000)⟩, ⟨146, true, (341927/1000000)⟩, ⟨278, true, (159771/500000)⟩, ⟨258, true, (99587/250000)⟩, ⟨248, true, (42329/125000)⟩, ⟨14, true, (163429/500000)⟩, ⟨13, true, (338667/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (27069/125000)⟩, ⟨148, true, (326657/1000000)⟩, ⟨146, true, (341927/1000000)⟩, ⟨278, true, (159771/500000)⟩, ⟨258, true, (99587/250000)⟩, ⟨248, true, (42329/125000)⟩, ⟨14, true, (163429/500000)⟩, ⟨13, true, (338667/1000000)⟩, ⟨25, true, (322197/1000000)⟩, ⟨35, true, (710311/1000000)⟩, ⟨58, true, (431951/1000000)⟩, ⟨48, true, (24373/100000)⟩, ⟨27, true, (136197/1000000)⟩, ⟨127, true, (167121/1000000)⟩, ⟨17, true, (70429/500000)⟩, ⟨579, true, (29351/250000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 38, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [9, 48, 64, 50, 32], ⟨358, true, (121821/1000000)⟩⟩, ⟨.polynomial 4, [10, 47, 66, 48, 31], ⟨356, true, (87789/500000)⟩⟩, ⟨.polynomial 40, [9, 1, 66, 49, 33], ⟨138, true, (108687/500000)⟩⟩, ⟨.polynomial 5, [12, 56, 64, 19, 37], ⟨357, true, (77389/500000)⟩⟩, ⟨.polynomial 7, [59, 69, 6, 73, 58, 11, 36], ⟨126, true, (27249/200000)⟩⟩, ⟨.polynomial 8, [12, 59, 51, 5, 70, 60, 30], ⟨16, true, (153173/1000000)⟩⟩, ⟨.polynomial 9, [56, 73, 69, 64, 15, 60, 38], ⟨256, true, (15661/125000)⟩⟩, ⟨.polynomial 41, [56, 58, 9, 64, 53, 12, 27], ⟨346, true, (67953/500000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (67953/500000)⟩, ⟨256, true, (15661/125000)⟩, ⟨16, true, (153173/1000000)⟩, ⟨126, true, (27249/200000)⟩, ⟨357, true, (77389/500000)⟩, ⟨138, true, (108687/500000)⟩, ⟨356, true, (87789/500000)⟩, ⟨358, true, (121821/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [62, 5, 59, 57, 13, 54, 32], ⟨468, true, (76599/500000)⟩⟩, ⟨.polynomial 42, [62, 10, 12, 52, 13, 48, 32], ⟨578, true, (15263/125000)⟩⟩, ⟨.polynomial 13, [19, 45, 9, 24, 74, 47, 36], ⟨137, true, (6239/50000)⟩⟩, ⟨.polynomial 18, [76, 5, 57], ⟨13, true, (339173/1000000)⟩⟩, ⟨.polynomial 19, [70, 66, 4], ⟨234, true, (160953/500000)⟩⟩, ⟨.polynomial 20, [71, 6, 11], ⟨235, true, (196933/500000)⟩⟩, ⟨.polynomial 21, [72, 9, 60], ⟨123, true, (64449/200000)⟩⟩, ⟨.polynomial 22, [69, 66, 6], ⟨248, true, (169599/500000)⟩⟩]
def state9 : List Endpoint := [⟨248, true, (169599/500000)⟩, ⟨123, true, (64449/200000)⟩, ⟨235, true, (196933/500000)⟩, ⟨234, true, (160953/500000)⟩, ⟨13, true, (339173/1000000)⟩, ⟨137, true, (6239/50000)⟩, ⟨578, true, (15263/125000)⟩, ⟨468, true, (76599/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [12, 60, 31], ⟨359, true, (182591/500000)⟩⟩, ⟨.polynomial 43, [54, 7, 52], ⟨158, true, (38513/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 71, 79, 30, 27, 4], ⟨357, true, (971/6250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 72, 80, 31, 30, 3, 60], ⟨478, true, (9303/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [53, 71, 79, 87, 26, 75, 21], ⟨146, true, (91477/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [51, 67, 15, 86, 31, 20, 3], ⟨568, true, (47959/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 61, 36, 84, 89, 76, 17], ⟨267, true, (49171/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 62, 37, 85, 87, 71, 20], ⟨378, true, (131343/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (131343/1000000)⟩, ⟨267, true, (49171/500000)⟩, ⟨568, true, (47959/250000)⟩, ⟨146, true, (91477/250000)⟩, ⟨478, true, (9303/62500)⟩, ⟨357, true, (971/6250)⟩, ⟨158, true, (38513/125000)⟩, ⟨359, true, (182591/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 16, 78, 82, 92, 12, 30], ⟨16, true, (80371/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 17, 79, 83, 78, 6, 67], ⟨567, true, (509/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 72, 21, 84, 10, 74, 27], ⟨468, true, (160679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [51, 73, 22, 85, 30, 3, 62], ⟨678, true, (66437/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 65, 41, 81, 15, 78, 77], ⟨347, true, (192167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 68, 18, 0, 12, 69, 65], ⟨579, true, (30473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 68, 74, 1, 18, 36, 90], ⟨17, true, (29467/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [49, 69, 75, 2, 16, 86, 83], ⟨127, true, (84217/500000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (84217/500000)⟩, ⟨17, true, (29467/200000)⟩, ⟨579, true, (30473/250000)⟩, ⟨347, true, (192167/1000000)⟩, ⟨678, true, (66437/500000)⟩, ⟨468, true, (160679/1000000)⟩, ⟨567, true, (509/5000)⟩, ⟨16, true, (80371/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨127, true, (84217/500000)⟩, ⟨17, true, (29467/200000)⟩, ⟨579, true, (30473/250000)⟩, ⟨678, true, (66437/500000)⟩, ⟨468, true, (160679/1000000)⟩, ⟨567, true, (509/5000)⟩, ⟨16, true, (80371/500000)⟩, ⟨267, true, (49171/500000)⟩, ⟨568, true, (47959/250000)⟩, ⟨146, true, (91477/250000)⟩, ⟨478, true, (9303/62500)⟩, ⟨248, true, (169599/500000)⟩, ⟨235, true, (196933/500000)⟩, ⟨578, true, (15263/125000)⟩, ⟨256, true, (15661/125000)⟩, ⟨356, true, (87789/500000)⟩, ⟨25, true, (322197/1000000)⟩, ⟨35, true, (710311/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 16, 18, 22, 25, 30, 40, 41, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [18, 36, 13, 38, 16, 68, 66], ⟨27, true, (69947/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [19, 37, 14, 39, 16, 48, 47], ⟨367, true, (51163/500000)⟩⟩, ⟨.polynomial 29, [13, 36], ⟨48, true, (10027/40000)⟩⟩, ⟨.polynomial 30, [20, 33], ⟨58, true, (442103/1000000)⟩⟩, ⟨.polynomial 31, [2, 9], ⟨35, true, (11109/15625)⟩⟩, ⟨.polynomial 32, [4, 66, 58], ⟨25, true, (162947/500000)⟩⟩, ⟨.polynomial 33, [71, 12, 53], ⟨13, true, (173371/500000)⟩⟩, ⟨.polynomial 34, [69, 8, 47], ⟨14, true, (66667/200000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (66667/200000)⟩, ⟨13, true, (173371/500000)⟩, ⟨25, true, (162947/500000)⟩, ⟨35, true, (11109/15625)⟩, ⟨58, true, (442103/1000000)⟩, ⟨48, true, (10027/40000)⟩, ⟨367, true, (51163/500000)⟩, ⟨27, true, (69947/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [62, 60, 12], ⟨248, true, (346679/1000000)⟩⟩, ⟨.polynomial 36, [23, 61, 17], ⟨258, true, (102531/250000)⟩⟩, ⟨.polynomial 37, [17, 62, 13], ⟨278, true, (40527/125000)⟩⟩, ⟨.polynomial 39, [51, 21, 47], ⟨148, true, (5232/15625)⟩⟩, ⟨.polynomial 1, [7, 61, 76, 63, 45], ⟨358, true, (15237/125000)⟩⟩, ⟨.polynomial 4, [8, 60, 78, 61, 44], ⟨356, true, (21959/125000)⟩⟩, ⟨.polynomial 40, [7, 1, 78, 62, 46], ⟨138, true, (218527/1000000)⟩⟩, ⟨.polynomial 5, [10, 68, 76, 27, 50], ⟨357, true, (77727/500000)⟩⟩]
def state13 : List Endpoint := [⟨357, true, (77727/500000)⟩, ⟨138, true, (218527/1000000)⟩, ⟨356, true, (21959/125000)⟩, ⟨358, true, (15237/125000)⟩, ⟨148, true, (5232/15625)⟩, ⟨278, true, (40527/125000)⟩, ⟨258, true, (102531/250000)⟩, ⟨248, true, (346679/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 7, [71, 81, 25, 85, 70, 9, 49], ⟨126, true, (34963/250000)⟩⟩, ⟨.polynomial 9, [68, 84, 80, 75, 12, 71, 50], ⟨256, true, (125363/1000000)⟩⟩, ⟨.polynomial 41, [68, 70, 27, 75, 65, 9, 39], ⟨346, true, (69751/500000)⟩⟩, ⟨.polynomial 42, [72, 7, 8, 63, 9, 59, 43], ⟨578, true, (31221/250000)⟩⟩, ⟨.polynomial 13, [15, 56, 7, 21, 84, 58, 47], ⟨137, true, (25153/200000)⟩⟩, ⟨.polynomial 19, [79, 75, 2], ⟨234, true, (162751/500000)⟩⟩, ⟨.polynomial 20, [80, 4, 8], ⟨235, true, (78807/200000)⟩⟩, ⟨.polynomial 24, [7, 68, 25], ⟨359, true, (185173/500000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (185173/500000)⟩, ⟨235, true, (78807/200000)⟩, ⟨234, true, (162751/500000)⟩, ⟨137, true, (25153/200000)⟩, ⟨578, true, (31221/250000)⟩, ⟨346, true, (69751/500000)⟩, ⟨256, true, (125363/1000000)⟩, ⟨126, true, (34963/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [62, 4, 60], ⟨158, true, (77721/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 78, 86, 24, 20, 2], ⟨357, true, (77739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 79, 87, 25, 23, 17, 68], ⟨478, true, (75439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 79, 86, 94, 19, 82, 15], ⟨146, true, (11611/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [59, 75, 34, 93, 24, 15, 3], ⟨568, true, (193713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 69, 30, 91, 96, 83, 12], ⟨267, true, (24697/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [59, 70, 31, 92, 94, 79, 15], ⟨378, true, (26297/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 12, 85, 89, 25, 26, 94], ⟨56, true, (349887/1000000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (349887/1000000)⟩, ⟨378, true, (26297/200000)⟩, ⟨267, true, (24697/250000)⟩, ⟨568, true, (193713/1000000)⟩, ⟨146, true, (11611/31250)⟩, ⟨478, true, (75439/500000)⟩, ⟨357, true, (77739/500000)⟩, ⟨158, true, (77721/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [58, 13, 86, 90, 100, 25, 24], ⟨16, true, (40681/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 14, 87, 91, 86, 7, 76], ⟨567, true, (12727/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 81, 17, 92, 25, 83, 22], ⟨468, true, (162889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 82, 18, 93, 24, 4, 71], ⟨678, true, (133773/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 74, 36, 89, 14, 87, 86], ⟨347, true, (48143/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 77, 16, 0, 13, 78, 74], ⟨579, true, (3061/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 77, 83, 1, 31, 30, 98], ⟨17, true, (5957/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 75, 19, 77, 33, 107, 105], ⟨27, true, (17539/125000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (17539/125000)⟩, ⟨17, true, (5957/40000)⟩, ⟨579, true, (3061/25000)⟩, ⟨347, true, (48143/250000)⟩, ⟨678, true, (133773/1000000)⟩, ⟨468, true, (162889/1000000)⟩, ⟨567, true, (12727/125000)⟩, ⟨16, true, (40681/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨27, true, (17539/125000)⟩, ⟨17, true, (5957/40000)⟩, ⟨579, true, (3061/25000)⟩, ⟨678, true, (133773/1000000)⟩, ⟨468, true, (162889/1000000)⟩, ⟨567, true, (12727/125000)⟩, ⟨16, true, (40681/250000)⟩, ⟨56, true, (349887/1000000)⟩, ⟨267, true, (24697/250000)⟩, ⟨568, true, (193713/1000000)⟩, ⟨146, true, (11611/31250)⟩, ⟨478, true, (75439/500000)⟩, ⟨235, true, (78807/200000)⟩, ⟨578, true, (31221/250000)⟩, ⟨256, true, (125363/1000000)⟩, ⟨356, true, (21959/125000)⟩, ⟨248, true, (346679/1000000)⟩, ⟨35, true, (11109/15625)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 20, 22, 26, 31, 35, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [18, 35, 13, 37, 15, 46, 45], ⟨367, true, (102337/1000000)⟩⟩, ⟨.polynomial 29, [17, 34], ⟨48, true, (64051/250000)⟩⟩, ⟨.polynomial 30, [19, 31], ⟨58, true, (442517/1000000)⟩⟩, ⟨.polynomial 31, [2, 8], ⟨35, true, (711003/1000000)⟩⟩, ⟨.polynomial 32, [4, 64, 56], ⟨25, true, (40789/125000)⟩⟩, ⟨.polynomial 33, [69, 11, 51], ⟨13, true, (87181/250000)⟩⟩, ⟨.polynomial 34, [67, 7, 45], ⟨14, true, (13397/40000)⟩⟩, ⟨.polynomial 35, [60, 58, 11], ⟨248, true, (348889/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (348889/1000000)⟩, ⟨14, true, (13397/40000)⟩, ⟨13, true, (87181/250000)⟩, ⟨25, true, (40789/125000)⟩, ⟨35, true, (711003/1000000)⟩, ⟨58, true, (442517/1000000)⟩, ⟨48, true, (64051/250000)⟩, ⟨367, true, (102337/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [22, 59, 17], ⟨258, true, (103019/250000)⟩⟩, ⟨.polynomial 37, [17, 60, 12], ⟨278, true, (325561/1000000)⟩⟩, ⟨.polynomial 39, [49, 21, 45], ⟨148, true, (168439/500000)⟩⟩, ⟨.polynomial 1, [7, 59, 74, 61, 43], ⟨358, true, (121899/1000000)⟩⟩, ⟨.polynomial 4, [8, 58, 76, 59, 42], ⟨356, true, (43919/250000)⟩⟩, ⟨.polynomial 40, [7, 1, 76, 60, 44], ⟨138, true, (54701/250000)⟩⟩, ⟨.polynomial 5, [10, 66, 74, 26, 48], ⟨357, true, (155481/1000000)⟩⟩, ⟨.polynomial 7, [69, 79, 25, 83, 68, 9, 47], ⟨126, true, (14071/100000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (14071/100000)⟩, ⟨357, true, (155481/1000000)⟩, ⟨138, true, (54701/250000)⟩, ⟨356, true, (43919/250000)⟩, ⟨358, true, (121899/1000000)⟩, ⟨148, true, (168439/500000)⟩, ⟨278, true, (325561/1000000)⟩, ⟨258, true, (103019/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [71, 74, 57, 82, 8, 23, 38], ⟨46, true, (178187/1000000)⟩⟩, ⟨.polynomial 9, [67, 83, 79, 74, 13, 70, 49], ⟨256, true, (62683/500000)⟩⟩, ⟨.polynomial 41, [67, 69, 28, 74, 64, 10, 39], ⟨346, true, (140383/1000000)⟩⟩, ⟨.polynomial 42, [71, 8, 9, 62, 10, 58, 42], ⟨578, true, (125497/1000000)⟩⟩, ⟨.polynomial 13, [16, 55, 8, 21, 83, 57, 46], ⟨137, true, (12599/100000)⟩⟩, ⟨.polynomial 16, [85, 4, 2], ⟨34, true, (41157/100000)⟩⟩, ⟨.polynomial 19, [79, 75, 3], ⟨234, true, (326383/1000000)⟩⟩, ⟨.polynomial 20, [80, 5, 10], ⟨235, true, (197021/500000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (197021/500000)⟩, ⟨234, true, (326383/1000000)⟩, ⟨34, true, (41157/100000)⟩, ⟨137, true, (12599/100000)⟩, ⟨578, true, (125497/1000000)⟩, ⟨346, true, (140383/1000000)⟩, ⟨256, true, (62683/500000)⟩, ⟨46, true, (178187/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [9, 68, 26], ⟨359, true, (370921/1000000)⟩⟩, ⟨.polynomial 43, [62, 5, 60], ⟨158, true, (311497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 78, 86, 26, 4, 3, 76], ⟨347, true, (96503/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 79, 87, 27, 23, 3], ⟨357, true, (77741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 80, 88, 28, 26, 20, 69], ⟨478, true, (151967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 80, 87, 95, 22, 83, 18], ⟨146, true, (372921/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [60, 76, 36, 94, 27, 18, 4], ⟨568, true, (9693/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [59, 70, 32, 92, 97, 84, 15], ⟨267, true, (49447/500000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (49447/500000)⟩, ⟨568, true, (9693/50000)⟩, ⟨146, true, (372921/1000000)⟩, ⟨478, true, (151967/1000000)⟩, ⟨357, true, (77741/500000)⟩, ⟨347, true, (96503/500000)⟩, ⟨158, true, (311497/1000000)⟩, ⟨359, true, (370921/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 71, 33, 93, 95, 80, 18], ⟨378, true, (131519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 14, 86, 90, 28, 29, 95], ⟨56, true, (350043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 15, 87, 91, 101, 28, 27], ⟨16, true, (40807/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 16, 88, 92, 87, 7, 77], ⟨567, true, (101817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 82, 20, 93, 28, 84, 25], ⟨468, true, (163487/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 83, 21, 94, 27, 4, 72], ⟨678, true, (6701/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 77, 17, 11, 13, 78, 74], ⟨579, true, (122501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 77, 83, 12, 33, 32, 98], ⟨17, true, (149329/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (149329/1000000)⟩, ⟨579, true, (122501/1000000)⟩, ⟨678, true, (6701/50000)⟩, ⟨468, true, (163487/1000000)⟩, ⟨567, true, (101817/1000000)⟩, ⟨16, true, (40807/250000)⟩, ⟨56, true, (350043/1000000)⟩, ⟨378, true, (131519/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (149329/1000000)⟩, ⟨579, true, (122501/1000000)⟩, ⟨678, true, (6701/50000)⟩, ⟨468, true, (163487/1000000)⟩, ⟨567, true, (101817/1000000)⟩, ⟨16, true, (40807/250000)⟩, ⟨56, true, (350043/1000000)⟩, ⟨267, true, (49447/500000)⟩, ⟨568, true, (9693/50000)⟩, ⟨146, true, (372921/1000000)⟩, ⟨478, true, (151967/1000000)⟩, ⟨235, true, (197021/500000)⟩, ⟨578, true, (125497/1000000)⟩, ⟨256, true, (62683/500000)⟩, ⟨358, true, (121899/1000000)⟩, ⟨248, true, (348889/1000000)⟩, ⟨25, true, (40789/125000)⟩, ⟨35, true, (711003/1000000)⟩, ⟨367, true, (102337/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 16, 20, 22, 28, 32, 35, 36, 39, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [19, 36, 12, 38, 16, 66, 64], ⟨27, true, (140359/1000000)⟩⟩, ⟨.polynomial 29, [16, 35], ⟨48, true, (257837/1000000)⟩⟩, ⟨.polynomial 30, [19, 32], ⟨58, true, (221267/500000)⟩⟩, ⟨.polynomial 31, [21, 7], ⟨35, true, (177751/250000)⟩⟩, ⟨.polynomial 32, [3, 63, 55], ⟨25, true, (326359/1000000)⟩⟩, ⟨.polynomial 33, [68, 10, 50], ⟨13, true, (87307/250000)⟩⟩, ⟨.polynomial 34, [66, 6, 46], ⟨14, true, (335329/1000000)⟩⟩, ⟨.polynomial 35, [59, 57, 10], ⟨248, true, (349487/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (349487/1000000)⟩, ⟨14, true, (335329/1000000)⟩, ⟨13, true, (87307/250000)⟩, ⟨25, true, (326359/1000000)⟩, ⟨35, true, (177751/250000)⟩, ⟨58, true, (221267/500000)⟩, ⟨48, true, (257837/1000000)⟩, ⟨27, true, (140359/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [21, 58, 16], ⟨258, true, (206113/500000)⟩⟩, ⟨.polynomial 37, [16, 59, 11], ⟨278, true, (162957/500000)⟩⟩, ⟨.polynomial 39, [50, 20, 46], ⟨148, true, (337967/1000000)⟩⟩, ⟨.polynomial 40, [5, 25, 73, 57, 43], ⟨138, true, (109437/500000)⟩⟩, ⟨.polynomial 5, [8, 63, 71, 23, 47], ⟨357, true, (155483/1000000)⟩⟩, ⟨.polynomial 7, [66, 76, 22, 80, 65, 7, 46], ⟨126, true, (140921/1000000)⟩⟩, ⟨.polynomial 44, [68, 71, 56, 79, 6, 20, 37], ⟨46, true, (89253/500000)⟩⟩, ⟨.polynomial 41, [63, 65, 24, 70, 60, 7, 37], ⟨346, true, (35151/250000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (35151/250000)⟩, ⟨46, true, (89253/500000)⟩, ⟨126, true, (140921/1000000)⟩, ⟨357, true, (155483/1000000)⟩, ⟨138, true, (109437/500000)⟩, ⟨148, true, (337967/1000000)⟩, ⟨278, true, (162957/500000)⟩, ⟨258, true, (206113/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [67, 5, 6, 59, 7, 56, 40], ⟨578, true, (62839/500000)⟩⟩, ⟨.polynomial 13, [13, 53, 31, 17, 79, 55, 44], ⟨137, true, (63023/500000)⟩⟩, ⟨.polynomial 16, [81, 3, 2], ⟨34, true, (41211/100000)⟩⟩, ⟨.polynomial 19, [75, 71, 3], ⟨234, true, (81651/250000)⟩⟩, ⟨.polynomial 24, [7, 64, 21], ⟨359, true, (46373/125000)⟩⟩, ⟨.polynomial 43, [59, 4, 57], ⟨158, true, (155839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [57, 73, 81, 21, 3, 2, 71], ⟨347, true, (193113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 74, 82, 22, 21, 15, 65], ⟨478, true, (152281/1000000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (152281/1000000)⟩, ⟨347, true, (193113/1000000)⟩, ⟨158, true, (155839/500000)⟩, ⟨359, true, (46373/125000)⟩, ⟨234, true, (81651/250000)⟩, ⟨34, true, (41211/100000)⟩, ⟨137, true, (63023/500000)⟩, ⟨578, true, (62839/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 74, 81, 89, 17, 77, 13], ⟨146, true, (373379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [56, 70, 30, 88, 22, 39, 3], ⟨568, true, (6059/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 66, 26, 86, 91, 78, 12], ⟨267, true, (2473/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [56, 67, 27, 87, 89, 74, 15], ⟨378, true, (16441/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 12, 80, 84, 23, 24, 89], ⟨56, true, (350069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 13, 81, 85, 95, 23, 22], ⟨16, true, (163357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 75, 16, 86, 22, 77, 19], ⟨468, true, (6549/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [56, 76, 17, 87, 21, 3, 67], ⟨678, true, (33521/250000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (33521/250000)⟩, ⟨468, true, (6549/40000)⟩, ⟨16, true, (163357/1000000)⟩, ⟨56, true, (350069/1000000)⟩, ⟨378, true, (16441/125000)⟩, ⟨267, true, (2473/25000)⟩, ⟨568, true, (6059/31250)⟩, ⟨146, true, (373379/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 72, 14, 9, 11, 73, 69], ⟨579, true, (122507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 72, 77, 10, 27, 26, 91], ⟨17, true, (18679/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [53, 70, 17, 72, 29, 100, 98], ⟨27, true, (35091/250000)⟩⟩, ⟨.polynomial 29, [27, 69], ⟨48, true, (258279/1000000)⟩⟩, ⟨.polynomial 32, [1, 95, 87], ⟨25, true, (81591/250000)⟩⟩, ⟨.polynomial 33, [100, 7, 82], ⟨13, true, (349357/1000000)⟩⟩, ⟨.polynomial 34, [98, 4, 78], ⟨14, true, (41929/125000)⟩⟩, ⟨.polynomial 35, [91, 89, 8], ⟨248, true, (13989/40000)⟩⟩]
def state26 : List Endpoint := [⟨248, true, (13989/40000)⟩, ⟨14, true, (41929/125000)⟩, ⟨13, true, (349357/1000000)⟩, ⟨25, true, (81591/250000)⟩, ⟨48, true, (258279/1000000)⟩, ⟨27, true, (35091/250000)⟩, ⟨17, true, (18679/125000)⟩, ⟨579, true, (122507/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨248, true, (13989/40000)⟩, ⟨14, true, (41929/125000)⟩, ⟨13, true, (349357/1000000)⟩, ⟨25, true, (81591/250000)⟩, ⟨48, true, (258279/1000000)⟩, ⟨27, true, (35091/250000)⟩, ⟨17, true, (18679/125000)⟩, ⟨579, true, (122507/1000000)⟩, ⟨678, true, (33521/250000)⟩, ⟨16, true, (163357/1000000)⟩, ⟨56, true, (350069/1000000)⟩, ⟨267, true, (2473/25000)⟩, ⟨568, true, (6059/31250)⟩, ⟨146, true, (373379/1000000)⟩, ⟨478, true, (152281/1000000)⟩, ⟨357, true, (155483/1000000)⟩, ⟨35, true, (177751/250000)⟩, ⟨58, true, (221267/500000)⟩, ⟨256, true, (62683/500000)⟩, ⟨358, true, (121899/1000000)⟩, ⟨367, true, (102337/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 27, 36, 37, 53, 54, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [18, 51, 12], ⟨258, true, (206127/500000)⟩⟩, ⟨.polynomial 37, [12, 52, 9], ⟨278, true, (81501/250000)⟩⟩, ⟨.polynomial 45, [17, 47, 9], ⟨359, true, (37099/100000)⟩⟩, ⟨.polynomial 39, [44, 17, 40], ⟨148, true, (338281/1000000)⟩⟩, ⟨.polynomial 40, [6, 23, 67, 51, 37], ⟨138, true, (54723/250000)⟩⟩, ⟨.polynomial 7, [59, 69, 18, 73, 58, 7, 39], ⟨126, true, (140987/1000000)⟩⟩, ⟨.polynomial 44, [61, 64, 49, 72, 6, 16, 31], ⟨46, true, (89309/500000)⟩⟩, ⟨.polynomial 41, [56, 58, 20, 63, 53, 7, 31], ⟨346, true, (70341/500000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (70341/500000)⟩, ⟨46, true, (89309/500000)⟩, ⟨126, true, (140987/1000000)⟩, ⟨138, true, (54723/250000)⟩, ⟨148, true, (338281/1000000)⟩, ⟨359, true, (37099/100000)⟩, ⟨278, true, (81501/250000)⟩, ⟨258, true, (206127/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [60, 4, 6, 52, 7, 49, 34], ⟨578, true, (125727/1000000)⟩⟩, ⟨.polynomial 13, [25, 46, 28, 15, 72, 48, 38], ⟨137, true, (126061/1000000)⟩⟩, ⟨.polynomial 16, [74, 3, 2], ⟨34, true, (4123/10000)⟩⟩, ⟨.polynomial 19, [68, 64, 3], ⟨234, true, (163341/500000)⟩⟩, ⟨.polynomial 43, [51, 3, 49], ⟨158, true, (311727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [49, 65, 73, 18, 2, 1, 63], ⟨347, true, (193151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 66, 74, 19, 18, 14, 57], ⟨478, true, (152377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [50, 66, 73, 81, 16, 69, 11], ⟨146, true, (373503/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (373503/1000000)⟩, ⟨478, true, (152377/1000000)⟩, ⟨347, true, (193151/1000000)⟩, ⟨158, true, (311727/1000000)⟩, ⟨234, true, (163341/500000)⟩, ⟨34, true, (4123/10000)⟩, ⟨137, true, (126061/1000000)⟩, ⟨578, true, (125727/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 62, 25, 80, 33, 35, 3], ⟨568, true, (38779/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [48, 58, 23, 78, 83, 70, 11], ⟨267, true, (6183/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [49, 59, 24, 79, 81, 66, 13], ⟨378, true, (13153/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 11, 72, 76, 22, 35, 81], ⟨56, true, (87519/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 12, 73, 77, 87, 22, 21], ⟨16, true, (163389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 67, 15, 78, 21, 69, 17], ⟨468, true, (163803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 68, 16, 79, 20, 3, 59], ⟨678, true, (134101/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 64, 13, 9, 20, 65, 61], ⟨579, true, (30627/250000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (30627/250000)⟩, ⟨678, true, (134101/1000000)⟩, ⟨468, true, (163803/1000000)⟩, ⟨16, true, (163389/1000000)⟩, ⟨56, true, (87519/250000)⟩, ⟨378, true, (13153/100000)⟩, ⟨267, true, (6183/62500)⟩, ⟨568, true, (38779/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [46, 64, 69, 10, 26, 25, 83], ⟨17, true, (74729/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [46, 62, 16, 64, 28, 92, 90], ⟨27, true, (28073/200000)⟩⟩, ⟨.polynomial 29, [26, 61], ⟨48, true, (51691/200000)⟩⟩, ⟨.polynomial 32, [1, 87, 79], ⟨25, true, (65273/200000)⟩⟩, ⟨.polynomial 33, [92, 7, 74], ⟨13, true, (349389/1000000)⟩⟩, ⟨.polynomial 34, [90, 4, 70], ⟨14, true, (167729/500000)⟩⟩, ⟨.polynomial 35, [83, 81, 8], ⟨248, true, (349803/1000000)⟩⟩, ⟨.polynomial 36, [49, 82, 14], ⟨258, true, (412261/1000000)⟩⟩]
def state30 : List Endpoint := [⟨258, true, (412261/1000000)⟩, ⟨248, true, (349803/1000000)⟩, ⟨14, true, (167729/500000)⟩, ⟨13, true, (349389/1000000)⟩, ⟨25, true, (65273/200000)⟩, ⟨48, true, (51691/200000)⟩, ⟨27, true, (28073/200000)⟩, ⟨17, true, (74729/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨258, true, (412261/1000000)⟩, ⟨248, true, (349803/1000000)⟩, ⟨14, true, (167729/500000)⟩, ⟨13, true, (349389/1000000)⟩, ⟨25, true, (65273/200000)⟩, ⟨48, true, (51691/200000)⟩, ⟨27, true, (28073/200000)⟩, ⟨17, true, (74729/500000)⟩, ⟨579, true, (30627/250000)⟩, ⟨678, true, (134101/1000000)⟩, ⟨16, true, (163389/1000000)⟩, ⟨56, true, (87519/250000)⟩, ⟨267, true, (6183/62500)⟩, ⟨146, true, (373503/1000000)⟩, ⟨478, true, (152377/1000000)⟩, ⟨357, true, (155483/1000000)⟩, ⟨35, true, (177751/250000)⟩, ⟨58, true, (221267/500000)⟩, ⟨256, true, (62683/500000)⟩, ⟨358, true, (121899/1000000)⟩, ⟨367, true, (102337/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [12, 49, 9], ⟨278, true, (326029/1000000)⟩⟩, ⟨.polynomial 45, [16, 44, 9], ⟨359, true, (370991/1000000)⟩⟩, ⟨.polynomial 39, [42, 16, 38], ⟨148, true, (338377/1000000)⟩⟩, ⟨.polynomial 40, [6, 22, 64, 48, 35], ⟨138, true, (13681/62500)⟩⟩, ⟨.polynomial 7, [56, 66, 17, 69, 55, 7, 37], ⟨126, true, (28201/200000)⟩⟩, ⟨.polynomial 44, [58, 61, 46, 68, 6, 16, 30], ⟨46, true, (89327/500000)⟩⟩, ⟨.polynomial 41, [53, 55, 19, 60, 50, 7, 30], ⟨346, true, (28141/200000)⟩⟩, ⟨.polynomial 42, [57, 4, 6, 49, 7, 47, 33], ⟨578, true, (125741/1000000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (125741/1000000)⟩, ⟨346, true, (28141/200000)⟩, ⟨46, true, (89327/500000)⟩, ⟨126, true, (28201/200000)⟩, ⟨138, true, (13681/62500)⟩, ⟨148, true, (338377/1000000)⟩, ⟨359, true, (370991/1000000)⟩, ⟨278, true, (326029/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [70, 2, 1], ⟨34, true, (412359/1000000)⟩⟩, ⟨.polynomial 19, [64, 60, 2], ⟨234, true, (65341/200000)⟩⟩, ⟨.polynomial 43, [48, 2, 46], ⟨158, true, (311741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [46, 61, 69, 17, 2, 1, 59], ⟨347, true, (193163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 62, 70, 18, 17, 13, 53], ⟨478, true, (38103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [47, 62, 69, 76, 15, 65, 10], ⟨146, true, (373537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [45, 58, 24, 76, 31, 33, 3], ⟨568, true, (193897/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [45, 55, 22, 74, 78, 66, 10], ⟨267, true, (9893/100000)⟩⟩]
def state32 : List Endpoint := [⟨267, true, (9893/100000)⟩, ⟨568, true, (193897/1000000)⟩, ⟨146, true, (373537/1000000)⟩, ⟨478, true, (38103/250000)⟩, ⟨347, true, (193163/1000000)⟩, ⟨158, true, (311741/1000000)⟩, ⟨234, true, (65341/200000)⟩, ⟨34, true, (412359/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [46, 56, 23, 75, 77, 62, 12], ⟨378, true, (131531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 10, 68, 72, 21, 33, 77], ⟨56, true, (350077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 11, 69, 73, 82, 21, 20], ⟨16, true, (163397/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 63, 14, 74, 20, 65, 16], ⟨468, true, (40957/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 64, 15, 75, 19, 3, 56], ⟨678, true, (67053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 60, 64, 9, 24, 23, 78], ⟨17, true, (29893/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 58, 14, 60, 38, 25, 83], ⟨37, true, (169271/500000)⟩⟩, ⟨.polynomial 29, [24, 57], ⟨48, true, (258513/1000000)⟩⟩]
def state33 : List Endpoint := [⟨48, true, (258513/1000000)⟩, ⟨37, true, (169271/500000)⟩, ⟨17, true, (29893/200000)⟩, ⟨678, true, (67053/500000)⟩, ⟨468, true, (40957/250000)⟩, ⟨16, true, (163397/1000000)⟩, ⟨56, true, (350077/1000000)⟩, ⟨378, true, (131531/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [86, 5, 68], ⟨13, true, (349397/1000000)⟩⟩, ⟨.polynomial 34, [84, 3, 65], ⟨14, true, (67093/200000)⟩⟩, ⟨.polynomial 35, [77, 75, 6], ⟨248, true, (87457/250000)⟩⟩, ⟨.polynomial 36, [45, 76, 12], ⟨258, true, (412263/1000000)⟩⟩, ⟨.polynomial 37, [12, 77, 7], ⟨278, true, (81509/250000)⟩⟩, ⟨.polynomial 39, [69, 16, 65], ⟨148, true, (84603/250000)⟩⟩, ⟨.polynomial 6, [5, 67, 87, 75, 59], ⟨139, true, (62337/500000)⟩⟩, ⟨.polynomial 7, [83, 93, 17, 96, 82, 6, 64], ⟨126, true, (141009/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (141009/1000000)⟩, ⟨139, true, (62337/500000)⟩, ⟨148, true, (84603/250000)⟩, ⟨278, true, (81509/250000)⟩, ⟨258, true, (412263/1000000)⟩, ⟨248, true, (87457/250000)⟩, ⟨14, true, (67093/200000)⟩, ⟨13, true, (349397/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨126, true, (141009/1000000)⟩, ⟨139, true, (62337/500000)⟩, ⟨148, true, (84603/250000)⟩, ⟨278, true, (81509/250000)⟩, ⟨258, true, (412263/1000000)⟩, ⟨248, true, (87457/250000)⟩, ⟨14, true, (67093/200000)⟩, ⟨13, true, (349397/1000000)⟩, ⟨48, true, (258513/1000000)⟩, ⟨37, true, (169271/500000)⟩, ⟨16, true, (163397/1000000)⟩, ⟨56, true, (350077/1000000)⟩, ⟨378, true, (131531/1000000)⟩, ⟨267, true, (9893/100000)⟩, ⟨146, true, (373537/1000000)⟩, ⟨359, true, (370991/1000000)⟩, ⟨27, true, (28073/200000)⟩, ⟨357, true, (155483/1000000)⟩, ⟨35, true, (177751/250000)⟩, ⟨58, true, (221267/500000)⟩, ⟨256, true, (62683/500000)⟩, ⟨358, true, (121899/1000000)⟩, ⟨367, true, (102337/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨349, false, (12837702983/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨25, false, (82620987653/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 30, 38, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [53, 56, 42, 62, 5, 11, 27], ⟨46, true, (89333/500000)⟩⟩, ⟨.polynomial 41, [48, 50, 15, 55, 46, 6, 27], ⟨346, true, (140711/1000000)⟩⟩, ⟨.polynomial 42, [52, 4, 5, 45, 6, 43, 30], ⟨578, true, (62873/500000)⟩⟩, ⟨.polynomial 16, [64, 2, 1], ⟨34, true, (412377/1000000)⟩⟩, ⟨.polynomial 19, [59, 55, 2], ⟨234, true, (326711/1000000)⟩⟩, ⟨.polynomial 43, [44, 2, 42], ⟨158, true, (155873/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [42, 56, 64, 22, 2, 1, 54], ⟨347, true, (96583/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [43, 57, 65, 23, 15, 12, 49], ⟨478, true, (19053/125000)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (19053/125000)⟩, ⟨347, true, (96583/500000)⟩, ⟨158, true, (155873/500000)⟩, ⟨234, true, (326711/1000000)⟩, ⟨34, true, (412377/1000000)⟩, ⟨578, true, (62873/500000)⟩, ⟨346, true, (140711/1000000)⟩, ⟨46, true, (89333/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [43, 57, 64, 70, 14, 60, 10], ⟨146, true, (93387/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 26, 67, 18, 66, 10, 47], ⟨179, true, (96363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [42, 55, 20, 71, 29, 31, 4], ⟨568, true, (96949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [41, 9, 62, 66, 74, 18, 17], ⟨16, true, (817/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [41, 57, 12, 67, 17, 58, 14], ⟨468, true, (40959/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [42, 58, 13, 68, 16, 25, 50], ⟨678, true, (134107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 54, 58, 7, 21, 20, 71], ⟨17, true, (149467/1000000)⟩⟩, ⟨.polynomial 33, [76, 3, 60], ⟨13, true, (1747/5000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (1747/5000)⟩, ⟨17, true, (149467/1000000)⟩, ⟨678, true, (134107/1000000)⟩, ⟨468, true, (40959/250000)⟩, ⟨16, true, (817/5000)⟩, ⟨568, true, (96949/500000)⟩, ⟨179, true, (96363/1000000)⟩, ⟨146, true, (93387/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨13, true, (1747/5000)⟩, ⟨17, true, (149467/1000000)⟩, ⟨678, true, (134107/1000000)⟩, ⟨468, true, (40959/250000)⟩, ⟨568, true, (96949/500000)⟩, ⟨179, true, (96363/1000000)⟩, ⟨146, true, (93387/250000)⟩, ⟨478, true, (19053/125000)⟩, ⟨267, true, (9893/100000)⟩, ⟨359, true, (370991/1000000)⟩, ⟨35, true, (177751/250000)⟩, ⟨256, true, (62683/500000)⟩, ⟨367, true, (102337/1000000)⟩, ⟨158, false, (12865678599/15625000000)⟩, ⟨134, false, (175223807283/200000000000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 29, 31, 34, 36, 38, 39, 41, 42, 44, 45, 47, 50, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 75, 76, 77, 78, 80] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [32, 30, 3], ⟨248, true, (87459/250000)⟩⟩, ⟨.polynomial 36, [12, 31, 5], ⟨258, true, (51533/125000)⟩⟩, ⟨.polynomial 37, [10, 32, 4], ⟨278, true, (326037/1000000)⟩⟩, ⟨.polynomial 39, [27, 10, 23], ⟨148, true, (42303/125000)⟩⟩, ⟨.polynomial 7, [37, 43, 10, 45, 36, 4, 23], ⟨126, true, (141011/1000000)⟩⟩, ⟨.polynomial 41, [34, 35, 11, 39, 32, 4, 20], ⟨346, true, (70357/500000)⟩⟩, ⟨.polynomial 42, [37, 2, 3, 31, 4, 30, 22], ⟨578, true, (31437/250000)⟩⟩, ⟨.polynomial 19, [42, 39, 1], ⟨234, true, (163357/500000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (163357/500000)⟩, ⟨578, true, (31437/250000)⟩, ⟨346, true, (70357/500000)⟩, ⟨126, true, (141011/1000000)⟩, ⟨148, true, (42303/125000)⟩, ⟨278, true, (326037/1000000)⟩, ⟨258, true, (51533/125000)⟩, ⟨248, true, (87459/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [43, 3, 35], ⟨123, true, (327011/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [27, 33, 10, 46, 49, 41, 4], ⟨267, true, (98931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [27, 37, 5, 45, 9, 38, 6], ⟨468, true, (163839/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [24, 31, 4, 33, 21, 11, 49], ⟨37, true, (21159/62500)⟩⟩, ⟨.polynomial 46, [47, 2, 24], ⟨237, true, (73567/250000)⟩⟩, ⟨.polynomial 35, [45, 43, 2], ⟨248, true, (349839/1000000)⟩⟩, ⟨.polynomial 47, [6, 19, 47, 40, 5, 37, 28], ⟨279, true, (63463/500000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (63463/500000)⟩, ⟨248, true, (349839/1000000)⟩, ⟨237, true, (73567/250000)⟩, ⟨37, true, (21159/62500)⟩, ⟨468, true, (163839/1000000)⟩, ⟨267, true, (98931/1000000)⟩, ⟨123, true, (327011/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-1747/5000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-349839/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-370991/1000000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-73567/250000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-63463/500000),[])]
def factor6 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-21159/62500),[])]
def factor11 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation14
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation14
def factor14 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (1747/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((1747/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (349839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((349839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (370991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((370991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (73567/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((73567/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (63463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((63463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (21159/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((21159/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation14.terms (by simpa [CoordinateRelation14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123601/1000000),(477497/1000000)), ((12353/100000),(464521/1000000)), ((113119/200000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(384237/1000000)), ((31307/125000),(173437/250000)), ((103053/250000),(195819/250000)), ((73453/100000),1), ((7909/62500),(476759/1000000)), ((12353/100000),(504913/1000000)), ((702631/1000000),1)]

def box0 : Box := [((123601/1000000),(477497/1000000)), ((12353/100000),(464521/1000000)), ((565583/1000000),(13686/15625)), ((106037/200000),(13686/15625)), ((106037/200000),(13686/15625)), ((106037/200000),(876399/1000000)), ((176687/500000),(646257/1000000)), ((123601/1000000),(384237/1000000)), ((31307/125000),(346881/500000)), ((391119/1000000),(195819/250000)), ((22953/31250),1), ((126513/1000000),(476759/1000000)), ((12353/100000),(504913/1000000)), ((702617/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(126513/1000000)⟩, ⟨1,0,false,(477497/1000000)⟩, ⟨2,11,false,(476759/1000000)⟩, ⟨3,12,false,(504913/1000000)⟩, ⟨4,9,true,(391119/1000000)⟩, ⟨5,8,true,(31307/125000)⟩, ⟨6,9,false,(195819/250000)⟩, ⟨7,7,false,(384237/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123601/1000000),(477497/1000000)), ((12353/100000),(464521/1000000)), ((113119/200000),(13686/15625)), ((530199/1000000),(13686/15625)), ((106037/200000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(384237/1000000)), ((31307/125000),(173437/250000)), ((103053/250000),(195819/250000)), ((73453/100000),1), ((7909/62500),(476759/1000000)), ((12353/100000),(504913/1000000)), ((702617/1000000),1)]
def cutGroup1 : List Cut := [⟨8,6,true,(176693/500000)⟩, ⟨9,8,false,(173437/250000)⟩, ⟨10,9,true,(103053/250000)⟩, ⟨11,2,true,(113119/200000)⟩, ⟨0,11,true,(7909/62500)⟩, ⟨12,10,true,(73453/100000)⟩, ⟨13,3,true,(530199/1000000)⟩, ⟨14,5,true,(530199/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨15,13,true,(702631/1000000)⟩, ⟨16,4,true,(530199/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR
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
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7801074499/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1140977983/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4068760217/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-3874778517/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((9997515731/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-72981/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-131377192407/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3739306299/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (2573012591/3125000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨237, false, (73664562153/125000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨235, false, (376187/500000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨45, false, (330410573499/500000000000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (30267737089/100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35357079581/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2573012591/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2573012591/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2567535943/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2567535943/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (35044761219/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((35044761219/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2067578677/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2067578677/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51563029879/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51563029879/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (825056649817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825056649817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17526757053/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17526757053/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (73664562153/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((73664562153/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329689910613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329689910613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2574247641/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2574247641/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (330410573499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((330410573499/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (47707959089/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((47707959089/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12913488827/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12913488827/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (23870291743/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((23870291743/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (660955148351/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((660955148351/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (30267737089/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-30267737089/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (24772689701/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-24772689701/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133643495249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133643495249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1939/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1939/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2736671637/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2736671637/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (35357079581/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35357079581/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 42, 63, 44, 4], ⟨24, true, (52559/250000)⟩⟩, ⟨.polynomial 1, [62, 37, 59, 39, 19], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 2, [64, 36, 61, 39, 18], ⟨346, true, (15581/125000)⟩⟩, ⟨.polynomial 3, [63, 39, 61, 40, 21], ⟨138, true, (210381/1000000)⟩⟩, ⟨.polynomial 4, [65, 38, 63, 39, 20], ⟨356, true, (1083/6250)⟩⟩, ⟨.polynomial 5, [66, 46, 57, 54, 25], ⟨357, true, (68453/500000)⟩⟩, ⟨.polynomial 6, [66, 28, 57, 41, 18], ⟨139, true, (114747/1000000)⟩⟩, ⟨.polynomial 7, [51, 66, 35, 74, 50, 67, 25], ⟨126, true, (30613/250000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (30613/250000)⟩, ⟨139, true, (114747/1000000)⟩, ⟨357, true, (68453/500000)⟩, ⟨356, true, (1083/6250)⟩, ⟨138, true, (210381/1000000)⟩, ⟨346, true, (15581/125000)⟩, ⟨358, true, (59993/500000)⟩, ⟨24, true, (52559/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 51, 42, 7, 67, 52, 19], ⟨16, true, (17983/125000)⟩⟩, ⟨.polynomial 9, [47, 73, 65, 57, 70, 52, 27], ⟨256, true, (123453/1000000)⟩⟩, ⟨.polynomial 10, [9, 5, 53, 71, 74, 48, 20], ⟨46, true, (149543/1000000)⟩⟩, ⟨.polynomial 11, [54, 7, 50, 48, 53, 45, 20], ⟨468, true, (143803/1000000)⟩⟩, ⟨.polynomial 12, [78, 44, 53, 69, 64, 58, 13], ⟨27, true, (5173/50000)⟩⟩, ⟨.polynomial 13, [51, 63, 69, 46, 74, 1, 31], ⟨568, true, (83057/500000)⟩⟩, ⟨.polynomial 14, [1, 66, 55], ⟨25, true, (14473/50000)⟩⟩, ⟨.polynomial 15, [74, 4, 12], ⟨34, true, (367191/1000000)⟩⟩]
def state1 : List Endpoint := [⟨34, true, (367191/1000000)⟩, ⟨25, true, (14473/50000)⟩, ⟨568, true, (83057/500000)⟩, ⟨27, true, (5173/50000)⟩, ⟨468, true, (143803/1000000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨16, true, (17983/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [33, 68, 10], ⟨37, false, (322999/500000)⟩⟩, ⟨.polynomial 17, [76, 8, 51], ⟨13, true, (41233/125000)⟩⟩, ⟨.polynomial 18, [66, 61, 15], ⟨234, true, (38831/125000)⟩⟩, ⟨.polynomial 19, [67, 9, 14], ⟨235, true, (389733/1000000)⟩⟩, ⟨.polynomial 20, [68, 12, 54], ⟨123, true, (77113/250000)⟩⟩, ⟨.polynomial 21, [64, 60, 9], ⟨248, true, (329803/1000000)⟩⟩, ⟨.polynomial 22, [12, 61, 8], ⟨258, true, (382567/1000000)⟩⟩, ⟨.polynomial 23, [84, 38], ⟨58, true, (7407/20000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (7407/20000)⟩, ⟨258, true, (382567/1000000)⟩, ⟨248, true, (329803/1000000)⟩, ⟨123, true, (77113/250000)⟩, ⟨235, true, (389733/1000000)⟩, ⟨234, true, (38831/125000)⟩, ⟨13, true, (41233/125000)⟩, ⟨37, false, (322999/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 7], ⟨17, true, (121563/1000000)⟩⟩, ⟨.polynomial 25, [4, 33], ⟨127, true, (65381/500000)⟩⟩, ⟨.polynomial 26, [7], ⟨123, true, (38831/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 68, 79, 14, 88, 7], ⟨357, true, (152487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [48, 69, 80, 15, 4, 5], ⟨578, true, (105939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 24, 82, 88, 80, 22, 51], ⟨169, true, (99927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 64, 21, 89, 14, 67], ⟨346, true, (126569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [47, 65, 22, 90, 87, 69, 62], ⟨456, true, (72897/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (72897/500000)⟩, ⟨346, true, (126569/1000000)⟩, ⟨169, true, (99927/1000000)⟩, ⟨578, true, (105939/1000000)⟩, ⟨357, true, (152487/1000000)⟩, ⟨123, true, (38831/125000)⟩, ⟨127, true, (65381/500000)⟩, ⟨17, true, (121563/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [47, 65, 82, 91, 87, 69, 58], ⟨146, true, (327967/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [47, 63, 85, 87, 97, 76, 23], ⟨267, true, (19457/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [48, 64, 86, 88, 97, 12, 11], ⟨278, true, (12029/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [48, 62, 10, 89, 93, 71, 31], ⟨378, true, (130479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [47, 5, 79, 84, 101, 18, 91], ⟨16, true, (6107/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 6, 80, 85, 78, 9, 67], ⟨567, true, (50697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [47, 72, 30, 86, 16, 74, 64], ⟨468, true, (19079/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [48, 73, 31, 87, 16, 37, 62], ⟨568, true, (182787/1000000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (182787/1000000)⟩, ⟨468, true, (19079/125000)⟩, ⟨567, true, (50697/500000)⟩, ⟨16, true, (6107/40000)⟩, ⟨378, true, (130479/1000000)⟩, ⟨278, true, (12029/40000)⟩, ⟨267, true, (19457/200000)⟩, ⟨146, true, (327967/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (182787/1000000)⟩, ⟨468, true, (19079/125000)⟩, ⟨567, true, (50697/500000)⟩, ⟨16, true, (6107/40000)⟩, ⟨378, true, (130479/1000000)⟩, ⟨278, true, (12029/40000)⟩, ⟨267, true, (19457/200000)⟩, ⟨146, true, (327967/1000000)⟩, ⟨456, true, (72897/500000)⟩, ⟨169, true, (99927/1000000)⟩, ⟨578, true, (105939/1000000)⟩, ⟨123, true, (38831/125000)⟩, ⟨127, true, (65381/500000)⟩, ⟨248, true, (329803/1000000)⟩, ⟨234, true, (38831/125000)⟩, ⟨13, true, (41233/125000)⟩, ⟨25, true, (14473/50000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨126, true, (30613/250000)⟩, ⟨356, true, (1083/6250)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 18, 21, 22, 25, 30, 32, 35, 40, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 101, 103, 104, 105, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [27, 48, 18, 60, 5, 4, 37], ⟨678, true, (64629/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [26, 40, 13, 56, 15, 53, 52], ⟨347, true, (190899/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [27, 41, 14, 57, 58, 10, 9], ⟨467, true, (31963/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [28, 42, 15, 58, 16, 46, 44], ⟨478, true, (70329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [25, 44, 50, 2, 19, 69, 66], ⟨17, true, (2201/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [26, 45, 51, 3, 16, 62, 59], ⟨127, true, (167123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [27, 46, 52, 4, 54, 13, 15], ⟨167, true, (24241/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [27, 44, 17, 46, 23, 79, 77], ⟨27, true, (136199/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (136199/1000000)⟩, ⟨167, true, (24241/200000)⟩, ⟨127, true, (167123/1000000)⟩, ⟨17, true, (2201/15625)⟩, ⟨478, true, (70329/500000)⟩, ⟨467, true, (31963/250000)⟩, ⟨347, true, (190899/1000000)⟩, ⟨678, true, (64629/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [28, 45, 18, 47, 27, 56, 55], ⟨367, true, (102067/1000000)⟩⟩, ⟨.polynomial 27, [22, 44], ⟨48, true, (61169/250000)⟩⟩, ⟨.polynomial 28, [79, 41], ⟨58, true, (437437/1000000)⟩⟩, ⟨.polynomial 29, [2, 13], ⟨35, true, (710311/1000000)⟩⟩, ⟨.polynomial 30, [4, 75, 67], ⟨25, true, (322199/1000000)⟩⟩, ⟨.polynomial 31, [81, 16, 61], ⟨13, true, (13547/40000)⟩⟩, ⟨.polynomial 32, [78, 9, 56], ⟨14, true, (20429/62500)⟩⟩, ⟨.polynomial 33, [71, 68, 16], ⟨248, true, (42329/125000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (42329/125000)⟩, ⟨14, true, (20429/62500)⟩, ⟨13, true, (13547/40000)⟩, ⟨25, true, (322199/1000000)⟩, ⟨35, true, (710311/1000000)⟩, ⟨58, true, (437437/1000000)⟩, ⟨48, true, (61169/250000)⟩, ⟨367, true, (102067/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [33, 69, 16], ⟨258, true, (9981/25000)⟩⟩, ⟨.polynomial 35, [23, 70, 16], ⟨278, true, (319543/1000000)⟩⟩, ⟨.polynomial 36, [60, 15, 11], ⟨146, true, (342057/1000000)⟩⟩, ⟨.polynomial 37, [61, 15, 56], ⟨148, true, (163329/500000)⟩⟩, ⟨.polynomial 0, [92, 4, 90, 77, 43], ⟨24, true, (108471/500000)⟩⟩, ⟨.polynomial 1, [9, 71, 88, 73, 55], ⟨358, true, (60911/500000)⟩⟩, ⟨.polynomial 4, [10, 70, 90, 71, 54], ⟨356, true, (8779/50000)⟩⟩, ⟨.polynomial 38, [9, 1, 90, 72, 56], ⟨138, true, (10869/50000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (10869/50000)⟩, ⟨356, true, (8779/50000)⟩, ⟨358, true, (60911/500000)⟩, ⟨24, true, (108471/500000)⟩, ⟨148, true, (163329/500000)⟩, ⟨146, true, (342057/1000000)⟩, ⟨278, true, (319543/1000000)⟩, ⟨258, true, (9981/25000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 7, [81, 92, 5, 97, 80, 10, 58], ⟨126, true, (136263/1000000)⟩⟩, ⟨.polynomial 8, [11, 81, 73, 4, 93, 82, 53], ⟨16, true, (153231/1000000)⟩⟩, ⟨.polynomial 9, [78, 97, 92, 86, 14, 82, 60], ⟨256, true, (125289/1000000)⟩⟩, ⟨.polynomial 39, [78, 80, 8, 86, 75, 11, 50], ⟨346, true, (34041/250000)⟩⟩, ⟨.polynomial 11, [84, 4, 81, 79, 12, 76, 55], ⟨468, true, (383/2500)⟩⟩, ⟨.polynomial 40, [84, 9, 11, 74, 12, 71, 55], ⟨578, true, (122199/1000000)⟩⟩, ⟨.polynomial 17, [98, 4, 78], ⟨13, true, (339231/1000000)⟩⟩, ⟨.polynomial 18, [91, 87, 3], ⟨234, true, (80541/250000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (80541/250000)⟩, ⟨13, true, (339231/1000000)⟩, ⟨578, true, (122199/1000000)⟩, ⟨468, true, (383/2500)⟩, ⟨346, true, (34041/250000)⟩, ⟨256, true, (125289/1000000)⟩, ⟨16, true, (153231/1000000)⟩, ⟨126, true, (136263/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨234, true, (80541/250000)⟩, ⟨13, true, (339231/1000000)⟩, ⟨578, true, (122199/1000000)⟩, ⟨468, true, (383/2500)⟩, ⟨346, true, (34041/250000)⟩, ⟨256, true, (125289/1000000)⟩, ⟨16, true, (153231/1000000)⟩, ⟨126, true, (136263/1000000)⟩, ⟨138, true, (10869/50000)⟩, ⟨356, true, (8779/50000)⟩, ⟨358, true, (60911/500000)⟩, ⟨148, true, (163329/500000)⟩, ⟨278, true, (319543/1000000)⟩, ⟨14, true, (20429/62500)⟩, ⟨25, true, (322199/1000000)⟩, ⟨35, true, (710311/1000000)⟩, ⟨58, true, (437437/1000000)⟩, ⟨48, true, (61169/250000)⟩, ⟨27, true, (136199/1000000)⟩, ⟨127, true, (167123/1000000)⟩, ⟨17, true, (2201/15625)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 20, 21, 22, 24, 26, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [59, 5, 9], ⟨235, true, (393869/1000000)⟩⟩, ⟨.polynomial 21, [56, 54, 4], ⟨248, true, (212/625)⟩⟩, ⟨.polynomial 41, [42, 4, 40], ⟨158, true, (308199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [40, 57, 65, 21, 18, 2], ⟨357, true, (38841/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [41, 58, 66, 22, 21, 2, 47], ⟨478, true, (148983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [38, 53, 11, 71, 21, 15, 2], ⟨568, true, (192623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 53, 66, 72, 19, 57, 17], ⟨146, true, (2931/8000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 49, 27, 70, 75, 62, 14], ⟨267, true, (12293/125000)⟩⟩]
def state9 : List Endpoint := [⟨267, true, (12293/125000)⟩, ⟨146, true, (2931/8000)⟩, ⟨568, true, (192623/1000000)⟩, ⟨478, true, (148983/1000000)⟩, ⟨357, true, (38841/250000)⟩, ⟨158, true, (308199/1000000)⟩, ⟨248, true, (212/625)⟩, ⟨235, true, (393869/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 50, 28, 71, 73, 58, 16], ⟨378, true, (8209/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 13, 64, 68, 23, 24, 73], ⟨56, true, (43599/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 14, 65, 69, 79, 11, 23], ⟨16, true, (160751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 15, 66, 70, 65, 7, 55], ⟨567, true, (509/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [40, 60, 19, 71, 10, 62, 23], ⟨468, true, (160679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [41, 61, 20, 72, 25, 4, 51], ⟨678, true, (1063/8000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [40, 54, 33, 68, 14, 66, 65], ⟨347, true, (192197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 56, 61, 0, 16, 28, 76], ⟨17, true, (147343/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (147343/1000000)⟩, ⟨347, true, (192197/1000000)⟩, ⟨678, true, (1063/8000)⟩, ⟨468, true, (160679/1000000)⟩, ⟨567, true, (509/5000)⟩, ⟨16, true, (160751/1000000)⟩, ⟨56, true, (43599/125000)⟩, ⟨378, true, (8209/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [37, 54, 18, 56, 30, 85, 83], ⟨27, true, (139897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 55, 19, 57, 26, 65, 64], ⟨367, true, (102327/1000000)⟩⟩, ⟨.polynomial 27, [16, 54], ⟨48, true, (3932/15625)⟩⟩, ⟨.polynomial 28, [34, 51], ⟨58, true, (223859/500000)⟩⟩, ⟨.polynomial 29, [2, 8], ⟨35, true, (710977/1000000)⟩⟩, ⟨.polynomial 30, [4, 83, 75], ⟨25, true, (325897/1000000)⟩⟩, ⟨.polynomial 31, [88, 11, 70], ⟨13, true, (346751/1000000)⟩⟩, ⟨.polynomial 32, [86, 7, 65], ⟨14, true, (333343/1000000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (333343/1000000)⟩, ⟨13, true, (346751/1000000)⟩, ⟨25, true, (325897/1000000)⟩, ⟨35, true, (710977/1000000)⟩, ⟨58, true, (223859/500000)⟩, ⟨48, true, (3932/15625)⟩, ⟨367, true, (102327/1000000)⟩, ⟨27, true, (139897/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [79, 77, 11], ⟨248, true, (346679/1000000)⟩⟩, ⟨.polynomial 34, [30, 78, 19], ⟨258, true, (12841/31250)⟩⟩, ⟨.polynomial 35, [18, 79, 12], ⟨278, true, (324219/1000000)⟩⟩, ⟨.polynomial 37, [69, 22, 65], ⟨148, true, (334983/1000000)⟩⟩, ⟨.polynomial 1, [7, 78, 93, 80, 63], ⟨358, true, (121897/1000000)⟩⟩, ⟨.polynomial 4, [8, 77, 95, 78, 62], ⟨356, true, (87837/500000)⟩⟩, ⟨.polynomial 38, [7, 1, 95, 79, 64], ⟨138, true, (218533/1000000)⟩⟩, ⟨.polynomial 7, [87, 97, 24, 101, 86, 8, 66], ⟨126, true, (34977/250000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (34977/250000)⟩, ⟨138, true, (218533/1000000)⟩, ⟨356, true, (87837/500000)⟩, ⟨358, true, (121897/1000000)⟩, ⟨148, true, (334983/1000000)⟩, ⟨278, true, (324219/1000000)⟩, ⟨258, true, (12841/31250)⟩, ⟨248, true, (346679/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨126, true, (34977/250000)⟩, ⟨138, true, (218533/1000000)⟩, ⟨356, true, (87837/500000)⟩, ⟨358, true, (121897/1000000)⟩, ⟨148, true, (334983/1000000)⟩, ⟨278, true, (324219/1000000)⟩, ⟨258, true, (12841/31250)⟩, ⟨248, true, (346679/1000000)⟩, ⟨14, true, (333343/1000000)⟩, ⟨13, true, (346751/1000000)⟩, ⟨25, true, (325897/1000000)⟩, ⟨35, true, (710977/1000000)⟩, ⟨58, true, (223859/500000)⟩, ⟨48, true, (3932/15625)⟩, ⟨27, true, (139897/1000000)⟩, ⟨17, true, (147343/1000000)⟩, ⟨16, true, (160751/1000000)⟩, ⟨56, true, (43599/125000)⟩, ⟨146, true, (2931/8000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 22, 25, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 42, [54, 57, 40, 65, 7, 17, 23], ⟨46, true, (176793/1000000)⟩⟩, ⟨.polynomial 9, [50, 66, 62, 57, 12, 53, 33], ⟨256, true, (31341/250000)⟩⟩, ⟨.polynomial 39, [50, 52, 20, 57, 47, 9, 24], ⟨346, true, (34951/250000)⟩⟩, ⟨.polynomial 40, [54, 7, 8, 45, 9, 42, 27], ⟨578, true, (62491/500000)⟩⟩, ⟨.polynomial 15, [67, 3, 1], ⟨34, true, (409597/1000000)⟩⟩, ⟨.polynomial 18, [61, 57, 2], ⟨234, true, (81451/250000)⟩⟩, ⟨.polynomial 19, [62, 4, 8], ⟨235, true, (197019/500000)⟩⟩, ⟨.polynomial 41, [44, 3, 42], ⟨158, true, (155491/500000)⟩⟩]
def state13 : List Endpoint := [⟨158, true, (155491/500000)⟩, ⟨235, true, (197019/500000)⟩, ⟨234, true, (81451/250000)⟩, ⟨34, true, (409597/1000000)⟩, ⟨578, true, (62491/500000)⟩, ⟨346, true, (34951/250000)⟩, ⟨256, true, (31341/250000)⟩, ⟨46, true, (176793/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [42, 59, 67, 22, 3, 2, 57], ⟨347, true, (24081/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [43, 60, 68, 23, 20, 2], ⟨357, true, (155481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [44, 61, 69, 24, 23, 17, 50], ⟨478, true, (18877/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 56, 27, 74, 23, 14, 3], ⟨568, true, (4863/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [41, 56, 69, 75, 20, 60, 16], ⟨146, true, (372037/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [41, 52, 28, 73, 78, 65, 13], ⟨267, true, (49397/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [42, 53, 29, 74, 76, 61, 15], ⟨378, true, (65743/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 12, 67, 71, 25, 26, 76], ⟨56, true, (34991/100000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (34991/100000)⟩, ⟨378, true, (65743/500000)⟩, ⟨267, true, (49397/500000)⟩, ⟨146, true, (372037/1000000)⟩, ⟨568, true, (4863/25000)⟩, ⟨478, true, (18877/125000)⟩, ⟨357, true, (155481/1000000)⟩, ⟨347, true, (24081/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 13, 68, 72, 82, 25, 24], ⟨16, true, (162727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 14, 69, 73, 68, 7, 58], ⟨567, true, (101817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [43, 63, 18, 74, 25, 65, 22], ⟨468, true, (40727/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [44, 64, 19, 75, 24, 4, 54], ⟨678, true, (133777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 58, 63, 11, 29, 28, 78], ⟨17, true, (148927/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [40, 56, 17, 58, 31, 87, 85], ⟨27, true, (70157/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 57, 18, 59, 24, 67, 66], ⟨367, true, (51169/500000)⟩⟩, ⟨.polynomial 27, [30, 56], ⟨48, true, (64299/250000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (64299/250000)⟩, ⟨367, true, (51169/500000)⟩, ⟨27, true, (70157/500000)⟩, ⟨17, true, (148927/1000000)⟩, ⟨678, true, (133777/1000000)⟩, ⟨468, true, (40727/250000)⟩, ⟨567, true, (101817/1000000)⟩, ⟨16, true, (162727/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [35, 53], ⟨58, true, (224069/500000)⟩⟩, ⟨.polynomial 29, [2, 7], ⟨35, true, (142201/200000)⟩⟩, ⟨.polynomial 30, [4, 85, 77], ⟨25, true, (163157/500000)⟩⟩, ⟨.polynomial 31, [90, 10, 72], ⟨13, true, (348727/1000000)⟩⟩, ⟨.polynomial 32, [88, 7, 67], ⟨14, true, (334927/1000000)⟩⟩, ⟨.polynomial 33, [81, 79, 10], ⟨248, true, (87227/250000)⟩⟩, ⟨.polynomial 34, [28, 80, 18], ⟨258, true, (103221/250000)⟩⟩, ⟨.polynomial 35, [17, 81, 11], ⟨278, true, (325571/1000000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (325571/1000000)⟩, ⟨258, true, (103221/250000)⟩, ⟨248, true, (87227/250000)⟩, ⟨14, true, (334927/1000000)⟩, ⟨13, true, (348727/1000000)⟩, ⟨25, true, (163157/500000)⟩, ⟨35, true, (142201/200000)⟩, ⟨58, true, (224069/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨278, true, (325571/1000000)⟩, ⟨258, true, (103221/250000)⟩, ⟨248, true, (87227/250000)⟩, ⟨14, true, (334927/1000000)⟩, ⟨13, true, (348727/1000000)⟩, ⟨25, true, (163157/500000)⟩, ⟨35, true, (142201/200000)⟩, ⟨58, true, (224069/500000)⟩, ⟨48, true, (64299/250000)⟩, ⟨367, true, (51169/500000)⟩, ⟨27, true, (70157/500000)⟩, ⟨17, true, (148927/1000000)⟩, ⟨16, true, (162727/1000000)⟩, ⟨56, true, (34991/100000)⟩, ⟨146, true, (372037/1000000)⟩, ⟨478, true, (18877/125000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 21, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [36, 15, 32], ⟨148, true, (42127/125000)⟩⟩, ⟨.polynomial 1, [7, 45, 60, 47, 30], ⟨358, true, (1219/10000)⟩⟩, ⟨.polynomial 4, [8, 44, 62, 45, 29], ⟨356, true, (87839/500000)⟩⟩, ⟨.polynomial 38, [7, 1, 62, 46, 31], ⟨138, true, (218809/1000000)⟩⟩, ⟨.polynomial 7, [54, 64, 18, 68, 53, 8, 33], ⟨126, true, (140767/1000000)⟩⟩, ⟨.polynomial 42, [56, 59, 42, 67, 7, 18, 25], ⟨46, true, (178209/1000000)⟩⟩, ⟨.polynomial 9, [52, 68, 64, 59, 12, 55, 35], ⟨256, true, (125367/1000000)⟩⟩, ⟨.polynomial 39, [52, 54, 21, 59, 49, 9, 26], ⟨346, true, (140691/1000000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (140691/1000000)⟩, ⟨256, true, (125367/1000000)⟩, ⟨46, true, (178209/1000000)⟩, ⟨126, true, (140767/1000000)⟩, ⟨138, true, (218809/1000000)⟩, ⟨356, true, (87839/500000)⟩, ⟨358, true, (1219/10000)⟩, ⟨148, true, (42127/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [56, 7, 8, 47, 9, 44, 29], ⟨578, true, (62799/500000)⟩⟩, ⟨.polynomial 15, [69, 3, 1], ⟨34, true, (4119/10000)⟩⟩, ⟨.polynomial 18, [63, 59, 2], ⟨234, true, (326691/1000000)⟩⟩, ⟨.polynomial 19, [64, 4, 8], ⟨235, true, (78809/200000)⟩⟩, ⟨.polynomial 41, [46, 3, 44], ⟨158, true, (155799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [44, 61, 69, 23, 3, 2, 59], ⟨347, true, (193097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [45, 62, 70, 24, 20, 2], ⟨357, true, (77743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 63, 71, 25, 23, 17, 52], ⟨478, true, (15211/100000)⟩⟩]
def state18 : List Endpoint := [⟨478, true, (15211/100000)⟩, ⟨357, true, (77743/500000)⟩, ⟨347, true, (193097/1000000)⟩, ⟨158, true, (155799/500000)⟩, ⟨235, true, (78809/200000)⟩, ⟨234, true, (326691/1000000)⟩, ⟨34, true, (4119/10000)⟩, ⟨578, true, (62799/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [43, 58, 28, 76, 23, 14, 3], ⟨568, true, (48667/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [43, 58, 71, 77, 20, 62, 16], ⟨146, true, (373399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [43, 54, 29, 75, 80, 67, 13], ⟨267, true, (98901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [44, 55, 30, 76, 78, 63, 15], ⟨378, true, (411/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 12, 69, 73, 25, 26, 78], ⟨56, true, (175033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 13, 70, 74, 84, 25, 24], ⟨16, true, (163229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 14, 71, 75, 70, 7, 60], ⟨567, true, (50909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [45, 65, 18, 76, 25, 67, 22], ⟨468, true, (16351/100000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (16351/100000)⟩, ⟨567, true, (50909/500000)⟩, ⟨16, true, (163229/1000000)⟩, ⟨56, true, (175033/500000)⟩, ⟨378, true, (411/3125)⟩, ⟨267, true, (98901/1000000)⟩, ⟨146, true, (373399/1000000)⟩, ⟨568, true, (48667/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [46, 66, 19, 77, 24, 4, 56], ⟨678, true, (5361/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 60, 65, 11, 29, 28, 80], ⟨17, true, (14933/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [42, 58, 17, 60, 31, 89, 87], ⟨27, true, (70181/500000)⟩⟩, ⟨.polynomial 27, [29, 57], ⟨48, true, (5177/20000)⟩⟩, ⟨.polynomial 28, [34, 54], ⟨58, true, (89631/200000)⟩⟩, ⟨.polynomial 29, [38, 6], ⟨35, true, (355503/500000)⟩⟩, ⟨.polynomial 30, [3, 86, 78], ⟨25, true, (163181/500000)⟩⟩, ⟨.polynomial 31, [91, 9, 73], ⟨13, true, (349229/1000000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (349229/1000000)⟩, ⟨25, true, (163181/500000)⟩, ⟨35, true, (355503/500000)⟩, ⟨58, true, (89631/200000)⟩, ⟨48, true, (5177/20000)⟩, ⟨27, true, (70181/500000)⟩, ⟨17, true, (14933/100000)⟩, ⟨678, true, (5361/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [89, 6, 68], ⟨14, true, (33533/100000)⟩⟩, ⟨.polynomial 33, [82, 80, 9], ⟨248, true, (34951/100000)⟩⟩, ⟨.polynomial 34, [27, 81, 17], ⟨258, true, (82607/200000)⟩⟩, ⟨.polynomial 35, [16, 82, 10], ⟨278, true, (162963/500000)⟩⟩, ⟨.polynomial 37, [72, 20, 68], ⟨148, true, (33811/100000)⟩⟩, ⟨.polynomial 38, [5, 35, 96, 80, 65], ⟨138, true, (218879/1000000)⟩⟩, ⟨.polynomial 7, [88, 98, 20, 102, 87, 6, 67], ⟨126, true, (140977/1000000)⟩⟩, ⟨.polynomial 42, [90, 93, 76, 101, 5, 18, 59], ⟨46, true, (17853/100000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (17853/100000)⟩, ⟨126, true, (140977/1000000)⟩, ⟨138, true, (218879/1000000)⟩, ⟨148, true, (33811/100000)⟩, ⟨278, true, (162963/500000)⟩, ⟨258, true, (82607/200000)⟩, ⟨248, true, (34951/100000)⟩, ⟨14, true, (33533/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨46, true, (17853/100000)⟩, ⟨126, true, (140977/1000000)⟩, ⟨138, true, (218879/1000000)⟩, ⟨148, true, (33811/100000)⟩, ⟨278, true, (162963/500000)⟩, ⟨258, true, (82607/200000)⟩, ⟨248, true, (34951/100000)⟩, ⟨14, true, (33533/100000)⟩, ⟨13, true, (349229/1000000)⟩, ⟨25, true, (163181/500000)⟩, ⟨35, true, (355503/500000)⟩, ⟨58, true, (89631/200000)⟩, ⟨48, true, (5177/20000)⟩, ⟨27, true, (70181/500000)⟩, ⟨17, true, (14933/100000)⟩, ⟨16, true, (163229/1000000)⟩, ⟨146, true, (373399/1000000)⟩, ⟨357, true, (77743/500000)⟩, ⟨256, true, (125367/1000000)⟩, ⟨358, true, (1219/10000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 25, 33, 38, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [48, 50, 16, 55, 45, 6, 23], ⟨346, true, (8807/62500)⟩⟩, ⟨.polynomial 40, [52, 4, 5, 43, 6, 41, 26], ⟨578, true, (125781/1000000)⟩⟩, ⟨.polynomial 15, [65, 2, 1], ⟨34, true, (206221/500000)⟩⟩, ⟨.polynomial 18, [59, 55, 2], ⟨234, true, (5108/15625)⟩⟩, ⟨.polynomial 41, [42, 2, 40], ⟨158, true, (311781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [40, 56, 64, 18, 2, 1, 54], ⟨347, true, (38641/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [41, 57, 65, 19, 18, 12, 47], ⟨478, true, (38107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [38, 52, 22, 70, 18, 26, 2], ⟨568, true, (24337/125000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (24337/125000)⟩, ⟨478, true, (38107/250000)⟩, ⟨347, true, (38641/200000)⟩, ⟨158, true, (311781/1000000)⟩, ⟨234, true, (5108/15625)⟩, ⟨34, true, (206221/500000)⟩, ⟨578, true, (125781/1000000)⟩, ⟨346, true, (8807/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 52, 65, 71, 15, 56, 11], ⟨146, true, (186929/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 49, 23, 69, 74, 61, 10], ⟨267, true, (98927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 50, 24, 70, 72, 57, 12], ⟨378, true, (131529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 10, 63, 67, 20, 21, 72], ⟨56, true, (87523/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 11, 64, 68, 78, 20, 19], ⟨16, true, (163357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [39, 58, 14, 69, 19, 60, 16], ⟨468, true, (163749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [40, 59, 15, 70, 18, 3, 50], ⟨678, true, (134089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [36, 54, 58, 9, 23, 22, 73], ⟨17, true, (18679/125000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (18679/125000)⟩, ⟨678, true, (134089/1000000)⟩, ⟨468, true, (163749/1000000)⟩, ⟨16, true, (163357/1000000)⟩, ⟨56, true, (87523/250000)⟩, ⟨378, true, (131529/1000000)⟩, ⟨267, true, (98927/1000000)⟩, ⟨146, true, (186929/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [36, 52, 14, 54, 25, 82, 80], ⟨27, true, (140367/1000000)⟩⟩, ⟨.polynomial 27, [23, 51], ⟨48, true, (8103/31250)⟩⟩, ⟨.polynomial 28, [28, 48], ⟨58, true, (112039/250000)⟩⟩, ⟨.polynomial 30, [2, 78, 70], ⟨25, true, (326367/1000000)⟩⟩, ⟨.polynomial 31, [83, 7, 65], ⟨13, true, (349357/1000000)⟩⟩, ⟨.polynomial 32, [81, 5, 61], ⟨14, true, (41929/125000)⟩⟩, ⟨.polynomial 33, [74, 72, 8], ⟨248, true, (349749/1000000)⟩⟩, ⟨.polynomial 34, [41, 73, 15], ⟨258, true, (413063/1000000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (413063/1000000)⟩, ⟨248, true, (349749/1000000)⟩, ⟨14, true, (41929/125000)⟩, ⟨13, true, (349357/1000000)⟩, ⟨25, true, (326367/1000000)⟩, ⟨58, true, (112039/250000)⟩, ⟨48, true, (8103/31250)⟩, ⟨27, true, (140367/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [14, 74, 9], ⟨278, true, (5094/15625)⟩⟩, ⟨.polynomial 37, [65, 18, 61], ⟨148, true, (84607/250000)⟩⟩, ⟨.polynomial 38, [5, 45, 88, 72, 58], ⟨138, true, (218897/1000000)⟩⟩, ⟨.polynomial 7, [80, 90, 18, 94, 79, 6, 60], ⟨126, true, (141043/1000000)⟩⟩, ⟨.polynomial 42, [82, 85, 69, 93, 5, 16, 52], ⟨46, true, (178643/1000000)⟩⟩, ⟨.polynomial 39, [77, 79, 20, 84, 74, 6, 52], ⟨346, true, (14099/100000)⟩⟩, ⟨.polynomial 40, [81, 4, 5, 72, 6, 70, 55], ⟨578, true, (12583/100000)⟩⟩, ⟨.polynomial 15, [94, 2, 1], ⟨34, true, (412633/1000000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (412633/1000000)⟩, ⟨578, true, (12583/100000)⟩, ⟨346, true, (14099/100000)⟩, ⟨46, true, (178643/1000000)⟩, ⟨126, true, (141043/1000000)⟩, ⟨138, true, (218897/1000000)⟩, ⟨148, true, (84607/250000)⟩, ⟨278, true, (5094/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨34, true, (412633/1000000)⟩, ⟨578, true, (12583/100000)⟩, ⟨346, true, (14099/100000)⟩, ⟨126, true, (141043/1000000)⟩, ⟨138, true, (218897/1000000)⟩, ⟨148, true, (84607/250000)⟩, ⟨278, true, (5094/15625)⟩, ⟨248, true, (349749/1000000)⟩, ⟨14, true, (41929/125000)⟩, ⟨13, true, (349357/1000000)⟩, ⟨25, true, (326367/1000000)⟩, ⟨58, true, (112039/250000)⟩, ⟨48, true, (8103/31250)⟩, ⟨27, true, (140367/1000000)⟩, ⟨17, true, (18679/125000)⟩, ⟨16, true, (163357/1000000)⟩, ⟨35, true, (355503/500000)⟩, ⟨357, true, (77743/500000)⟩, ⟨256, true, (125367/1000000)⟩, ⟨358, true, (1219/10000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 42, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [56, 52, 2], ⟨234, true, (32699/100000)⟩⟩, ⟨.polynomial 41, [39, 2, 37], ⟨158, true, (31183/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [37, 53, 61, 15, 2, 1, 51], ⟨347, true, (193243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [38, 54, 62, 16, 15, 10, 44], ⟨478, true, (38131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [35, 49, 19, 67, 15, 23, 2], ⟨568, true, (194703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [35, 49, 62, 68, 13, 53, 10], ⟨146, true, (373983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [35, 46, 20, 66, 71, 58, 9], ⟨267, true, (19787/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [36, 47, 21, 67, 69, 54, 11], ⟨378, true, (131531/1000000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (131531/1000000)⟩, ⟨267, true, (19787/200000)⟩, ⟨146, true, (373983/1000000)⟩, ⟨568, true, (194703/1000000)⟩, ⟨478, true, (38131/250000)⟩, ⟨347, true, (193243/1000000)⟩, ⟨158, true, (31183/100000)⟩, ⟨234, true, (32699/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 10, 60, 64, 18, 24, 69], ⟨56, true, (350099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 11, 61, 65, 75, 18, 17], ⟨16, true, (163389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [36, 55, 13, 66, 17, 57, 15], ⟨468, true, (163827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [37, 56, 14, 67, 17, 3, 47], ⟨678, true, (67053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [33, 51, 55, 9, 21, 20, 70], ⟨17, true, (149459/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [33, 49, 14, 51, 23, 79, 77], ⟨27, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [34, 50, 15, 52, 30, 23, 76], ⟨37, true, (338547/1000000)⟩⟩, ⟨.polynomial 27, [22, 49], ⟨48, true, (129737/500000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (129737/500000)⟩, ⟨37, true, (338547/1000000)⟩, ⟨27, true, (8773/62500)⟩, ⟨17, true, (149459/1000000)⟩, ⟨678, true, (67053/500000)⟩, ⟨468, true, (163827/1000000)⟩, ⟨16, true, (163389/1000000)⟩, ⟨56, true, (350099/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [79, 6, 61], ⟨13, true, (349389/1000000)⟩⟩, ⟨.polynomial 32, [77, 4, 57], ⟨14, true, (335459/1000000)⟩⟩, ⟨.polynomial 33, [70, 68, 7], ⟨248, true, (349827/1000000)⟩⟩, ⟨.polynomial 34, [37, 69, 14], ⟨258, true, (41307/100000)⟩⟩, ⟨.polynomial 35, [13, 70, 8], ⟨278, true, (326041/1000000)⟩⟩, ⟨.polynomial 37, [61, 17, 57], ⟨148, true, (84631/250000)⟩⟩, ⟨.polynomial 6, [5, 59, 80, 68, 50], ⟨139, true, (4987/40000)⟩⟩, ⟨.polynomial 7, [76, 86, 17, 90, 75, 6, 56], ⟨126, true, (141061/1000000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (141061/1000000)⟩, ⟨139, true, (4987/40000)⟩, ⟨148, true, (84631/250000)⟩, ⟨278, true, (326041/1000000)⟩, ⟨258, true, (41307/100000)⟩, ⟨248, true, (349827/1000000)⟩, ⟨14, true, (335459/1000000)⟩, ⟨13, true, (349389/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [78, 81, 65, 89, 5, 15, 48], ⟨46, true, (178679/1000000)⟩⟩, ⟨.polynomial 39, [73, 75, 19, 80, 70, 6, 48], ⟨346, true, (141013/1000000)⟩⟩, ⟨.polynomial 40, [77, 4, 5, 68, 6, 66, 51], ⟨578, true, (25169/200000)⟩⟩, ⟨.polynomial 15, [90, 2, 1], ⟨34, true, (103173/250000)⟩⟩, ⟨.polynomial 18, [84, 80, 2], ⟨234, true, (327013/1000000)⟩⟩, ⟨.polynomial 41, [67, 2, 65], ⟨158, true, (62369/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 81, 89, 16, 2, 1, 79], ⟨347, true, (96627/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 82, 90, 17, 15, 12, 72], ⟨478, true, (1907/12500)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (1907/12500)⟩, ⟨347, true, (96627/500000)⟩, ⟨158, true, (62369/200000)⟩, ⟨234, true, (327013/1000000)⟩, ⟨34, true, (103173/250000)⟩, ⟨578, true, (25169/200000)⟩, ⟨346, true, (141013/1000000)⟩, ⟨46, true, (178679/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨478, true, (1907/12500)⟩, ⟨347, true, (96627/500000)⟩, ⟨158, true, (62369/200000)⟩, ⟨346, true, (141013/1000000)⟩, ⟨126, true, (141061/1000000)⟩, ⟨139, true, (4987/40000)⟩, ⟨148, true, (84631/250000)⟩, ⟨278, true, (326041/1000000)⟩, ⟨248, true, (349827/1000000)⟩, ⟨14, true, (335459/1000000)⟩, ⟨13, true, (349389/1000000)⟩, ⟨37, true, (338547/1000000)⟩, ⟨27, true, (8773/62500)⟩, ⟨17, true, (149459/1000000)⟩, ⟨16, true, (163389/1000000)⟩, ⟨378, true, (131531/1000000)⟩, ⟨58, true, (112039/250000)⟩, ⟨35, true, (355503/500000)⟩, ⟨357, true, (77743/500000)⟩, ⟨256, true, (125367/1000000)⟩, ⟨358, true, (1219/10000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (2067578677/2500000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (23870291743/50000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 24, 43, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [31, 18, 56, 11, 55, 5, 36], ⟨179, true, (96363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [31, 45, 15, 60, 17, 21, 3], ⟨568, true, (38941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [31, 45, 56, 61, 11, 49, 8], ⟨146, true, (187009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [31, 42, 16, 60, 63, 53, 7], ⟨267, true, (98937/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [31, 7, 54, 57, 65, 14, 13], ⟨16, true, (81699/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [31, 49, 9, 58, 13, 51, 11], ⟨468, true, (40963/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [32, 50, 10, 59, 13, 21, 41], ⟨678, true, (134111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 45, 49, 8, 17, 16, 62], ⟨17, true, (29893/200000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (29893/200000)⟩, ⟨678, true, (134111/1000000)⟩, ⟨468, true, (40963/250000)⟩, ⟨16, true, (81699/500000)⟩, ⟨267, true, (98937/1000000)⟩, ⟨146, true, (187009/500000)⟩, ⟨568, true, (38941/200000)⟩, ⟨179, true, (96363/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [16, 41], ⟨48, true, (64883/250000)⟩⟩, ⟨.polynomial 31, [68, 4, 53], ⟨13, true, (174699/500000)⟩⟩, ⟨.polynomial 32, [67, 2, 49], ⟨14, true, (67093/200000)⟩⟩, ⟨.polynomial 33, [61, 59, 5], ⟨248, true, (87463/250000)⟩⟩, ⟨.polynomial 34, [31, 60, 10], ⟨258, true, (25817/62500)⟩⟩, ⟨.polynomial 35, [9, 61, 6], ⟨278, true, (10189/31250)⟩⟩, ⟨.polynomial 37, [53, 14, 49], ⟨148, true, (1058/3125)⟩⟩, ⟨.polynomial 38, [5, 35, 73, 60, 46], ⟨138, true, (109451/500000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (109451/500000)⟩, ⟨148, true, (1058/3125)⟩, ⟨278, true, (10189/31250)⟩, ⟨258, true, (25817/62500)⟩, ⟨248, true, (87463/250000)⟩, ⟨14, true, (67093/200000)⟩, ⟨13, true, (174699/500000)⟩, ⟨48, true, (64883/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 7, [67, 75, 13, 78, 66, 6, 48], ⟨126, true, (70533/500000)⟩⟩, ⟨.polynomial 39, [64, 65, 14, 69, 61, 5, 41], ⟨346, true, (7051/50000)⟩⟩, ⟨.polynomial 40, [67, 3, 4, 59, 5, 57, 43], ⟨578, true, (2517/20000)⟩⟩, ⟨.polynomial 18, [72, 69, 1], ⟨234, true, (16351/50000)⟩⟩, ⟨.polynomial 20, [73, 3, 64], ⟨123, true, (163533/500000)⟩⟩, ⟨.polynomial 41, [58, 2, 56], ⟨158, true, (6237/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 71, 78, 34, 13, 10, 62], ⟨478, true, (38143/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [53, 67, 18, 82, 39, 43, 1], ⟨568, true, (97353/500000)⟩⟩]
def state32 : List Endpoint := [⟨568, true, (97353/500000)⟩, ⟨478, true, (38143/250000)⟩, ⟨158, true, (6237/20000)⟩, ⟨123, true, (163533/500000)⟩, ⟨234, true, (16351/50000)⟩, ⟨578, true, (2517/20000)⟩, ⟨346, true, (7051/50000)⟩, ⟨126, true, (70533/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨568, true, (97353/500000)⟩, ⟨478, true, (38143/250000)⟩, ⟨123, true, (163533/500000)⟩, ⟨234, true, (16351/50000)⟩, ⟨346, true, (7051/50000)⟩, ⟨126, true, (70533/500000)⟩, ⟨138, true, (109451/500000)⟩, ⟨148, true, (1058/3125)⟩, ⟨278, true, (10189/31250)⟩, ⟨248, true, (87463/250000)⟩, ⟨14, true, (67093/200000)⟩, ⟨13, true, (174699/500000)⟩, ⟨17, true, (29893/200000)⟩, ⟨179, true, (96363/1000000)⟩, ⟨35, true, (355503/500000)⟩, ⟨256, true, (125367/1000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (47707959089/100000000000)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 23, 41, 43, 45, 47, 49, 50, 51, 52, 53, 56, 59, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 83, 84, 85, 86] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [22, 30, 39, 42, 10, 33, 7], ⟨146, true, (93507/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [22, 28, 13, 41, 44, 37, 6], ⟨267, true, (49469/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [23, 29, 14, 42, 43, 34, 8], ⟨378, true, (32883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [23, 7, 39, 41, 47, 14, 13], ⟨16, true, (817/5000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [23, 35, 9, 42, 13, 36, 11], ⟨468, true, (163861/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [24, 36, 10, 43, 13, 2, 29], ⟨678, true, (4191/31250)⟩⟩, ⟨.polynomial 31, [48, 2, 37], ⟨13, true, (1747/5000)⟩⟩, ⟨.polynomial 33, [43, 41, 2], ⟨248, true, (349861/1000000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (349861/1000000)⟩, ⟨13, true, (1747/5000)⟩, ⟨678, true, (4191/31250)⟩, ⟨468, true, (163861/1000000)⟩, ⟨16, true, (817/5000)⟩, ⟨378, true, (32883/250000)⟩, ⟨267, true, (49469/500000)⟩, ⟨146, true, (93507/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 34, [23, 42, 8], ⟨258, true, (413073/1000000)⟩⟩, ⟨.polynomial 35, [7, 43, 3], ⟨278, true, (6521/20000)⟩⟩, ⟨.polynomial 37, [37, 11, 34], ⟨148, true, (84643/250000)⟩⟩, ⟨.polynomial 7, [48, 53, 10, 56, 47, 4, 34], ⟨126, true, (141067/1000000)⟩⟩, ⟨.polynomial 40, [47, 1, 2, 40, 3, 39, 30], ⟨578, true, (125851/1000000)⟩⟩, ⟨.polynomial 43, [16, 26, 50, 42, 15, 39, 30], ⟨279, true, (126967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [33, 45, 2, 52, 6, 46, 3], ⟨468, true, (163863/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [31, 39, 2, 40, 29, 8, 56], ⟨37, true, (84639/250000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (84639/250000)⟩, ⟨468, true, (163863/1000000)⟩, ⟨279, true, (126967/1000000)⟩, ⟨578, true, (125851/1000000)⟩, ⟨126, true, (141067/1000000)⟩, ⟨148, true, (84643/250000)⟩, ⟨278, true, (6521/20000)⟩, ⟨258, true, (413073/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨37, true, (84639/250000)⟩, ⟨468, true, (163863/1000000)⟩, ⟨279, true, (126967/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 50, 52, 55] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [4, 3, 1], ⟨248, true, (349863/1000000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (349863/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-349863/1000000),[])]
def factor1 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-126967/1000000),[])]
def factor2 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-84639/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨248, true, (349863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((349863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (126967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((126967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (84639/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((84639/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((123601/1000000),(477497/1000000)), ((12353/100000),(464521/1000000)), ((113119/200000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(384227/1000000)), ((250497/1000000),(173437/250000)), ((206113/500000),(195819/250000)), ((73453/100000),1), ((7909/62500),(119183/250000)), ((12353/100000),(504913/1000000)), ((702631/1000000),1)]

def cutGroup0 : List Cut := [⟨0,11,false,(119183/250000)⟩, ⟨1,8,true,(250497/1000000)⟩, ⟨2,7,false,(384227/1000000)⟩, ⟨3,9,true,(206113/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact coordinate_bounds p hbox hs hstate35


end Stage1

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpm
