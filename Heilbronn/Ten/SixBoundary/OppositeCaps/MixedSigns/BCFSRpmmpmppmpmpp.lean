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

/-! The scalar contradiction of the BC/FS route Rpmmpmppmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpp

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) true] ++ base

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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  exact ht17

def seeds : List Endpoint := [⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨345, false, (7272222653/15625000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨235, false, (376187/500000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (106037/200000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (44194749809/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (325215751543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((325215751543/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (657101544329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((657101544329/1000000000000))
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
    cap_seed hs (3,4,5) true (7272222653/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((7272222653/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (87647/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((87647/100000))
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
    cap_seed hs (2,5,9) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((376187/500000))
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
    cap_seed hs (2,4,8) false (65682924741/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((65682924741/100000000000))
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
    cap_seed hs (0,8,9) true (876040763/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((876040763/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (376399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((376399/500000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (296356781441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-296356781441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (4954537663/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4954537663/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,3,1,8⟩
def clause : Clause := [[(-1,[237, 178]), (1,[127, 378]), (-1,[278, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,1,7,9⟩
def clause : Clause := [[(1,[128, 789]), (-1,[278, 189]), (-1,[289, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 8 0 3 1 9
def clause : Clause := [[(-1,[13, 289]), (-1,[139, 28]), (-1,[19, 238]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 8 3 1 7 9
def clause : Clause := [[(1,[137, 289]), (-1,[179, 238]), (-1,[379, 128]), (-1,[139, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 1 7 8
def clause : Clause := [[(1,[127, 389]), (-1,[178, 239]), (-1,[278, 139]), (-1,[128, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (1,[457, 18]), (-1,[57, 148]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 2 3 5 7
def clause : Clause := [[(-1,[235, 178]), (1,[357, 128]), (-1,[257, 138]), (-1,[237, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(-1,[237, 189]), (-1,[379, 128]), (1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(-1,[257, 189]), (1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(-1,[128, 679]), (-1,[189, 267]), (1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,1,6,7,8⟩
def clause : Clause := [[(1,[126, 278]), (-1,[127, 268]), (-1,[128, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(1,[127, 789]), (-1,[278, 179]), (-1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(-1,[136, 289]), (-1,[169, 238]), (1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (1,[289, 147]), (-1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(1,[13, 368]), (-1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,2,5,7,8⟩
def clause : Clause := [[(-1,[125, 178]), (-1,[127, 158]), (1,[128, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,2,5,1,6⟩
def clause : Clause := [[(-1,[258, 168]), (1,[128, 568]), (-1,[268, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 7 4 5 8 9
def clause : Clause := [[(-1,[458, 279]), (1,[589, 247]), (-1,[489, 257]), (-1,[459, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 9 5 1 7 8
def clause : Clause := [[(1,[157, 689]), (-1,[178, 569]), (-1,[578, 169]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 7 9 2 4 6 8
def clause : Clause := [[(-1,[246, 789]), (1,[468, 279]), (-1,[268, 479]), (-1,[248, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (8,4,5,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (-1,[268, 279]), (1,[269, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,5,6,7,8⟩
def clause : Clause := [[(-1,[156, 178]), (1,[157, 168]), (-1,[158, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,1,6,8⟩
def clause : Clause := [[(1,[127, 678]), (-1,[267, 178]), (-1,[278, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(1,[147, 678]), (-1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(1,[245, 78]), (-1,[458, 27]), (-1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(-1,[267, 189]), (-1,[679, 128]), (1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨2,0,6,7,8⟩
def clause : Clause := [[(1,[26, 278]), (-1,[27, 268]), (-1,[28, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (-1,[478, 679]), (1,[479, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 6 0 4 1 8
def clause : Clause := [[(-1,[14, 268]), (-1,[148, 26]), (-1,[18, 246]), (1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 6 2 4 7 8
def clause : Clause := [[(-1,[247, 368]), (-1,[478, 236]), (1,[278, 346]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (-1,[267, 179]), (1,[279, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 7 0 2 1 8
def clause : Clause := [[(-1,[12, 678]), (1,[128, 67]), (-1,[18, 267]), (-1,[28, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 6 9 2 1 7 8
def clause : Clause := [[(1,[127, 689]), (-1,[178, 269]), (-1,[278, 169]), (-1,[128, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (1,[357, 289]), (-1,[257, 389]), (-1,[237, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(1,[167, 789]), (-1,[178, 679]), (-1,[179, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 3) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,7,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 71, 67], ⟨357, false, (15747/31250)⟩⟩, ⟨.polynomial 1, [6, 50, 28], ⟨127, false, (228251/500000)⟩⟩, ⟨.polynomial 2, [80, 57, 78, 59, 7], ⟨24, true, (209859/1000000)⟩⟩, ⟨.polynomial 3, [60, 53, 59, 55, 12], ⟨126, true, (173331/1000000)⟩⟩, ⟨.polynomial 4, [78, 49, 74, 51, 26], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 5, [80, 48, 77, 51, 25], ⟨346, true, (31161/250000)⟩⟩, ⟨.polynomial 6, [80, 49, 78, 50, 26], ⟨356, true, (86639/500000)⟩⟩, ⟨.polynomial 7, [53, 42, 52, 43, 10], ⟨148, true, (130691/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (130691/1000000)⟩, ⟨356, true, (86639/500000)⟩, ⟨346, true, (31161/250000)⟩, ⟨358, true, (59993/500000)⟩, ⟨126, true, (173331/1000000)⟩, ⟨24, true, (209859/1000000)⟩, ⟨127, false, (228251/500000)⟩, ⟨357, false, (15747/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 33, 73, 60, 23], ⟨129, true, (3889/40000)⟩⟩, ⟨.polynomial 9, [82, 38, 74, 53, 26], ⟨139, true, (57373/500000)⟩⟩, ⟨.polynomial 10, [62, 39, 1, 40, 18], ⟨189, true, (2263/20000)⟩⟩, ⟨.polynomial 11, [57, 38, 53, 3, 12], ⟨147, true, (46767/500000)⟩⟩, ⟨.polynomial 12, [83, 66, 79, 73, 11], ⟨27, true, (102983/1000000)⟩⟩, ⟨.polynomial 13, [74, 40, 62, 55, 11], ⟨378, true, (113677/1000000)⟩⟩, ⟨.polynomial 14, [69, 44, 66, 49, 21], ⟨148, true, (178449/1000000)⟩⟩, ⟨.polynomial 15, [70, 43, 63, 50, 22], ⟨489, true, (109679/1000000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (109679/1000000)⟩, ⟨148, true, (178449/1000000)⟩, ⟨378, true, (113677/1000000)⟩, ⟨27, true, (102983/1000000)⟩, ⟨147, true, (46767/500000)⟩, ⟨189, true, (2263/20000)⟩, ⟨139, true, (57373/500000)⟩, ⟨129, true, (3889/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 5, 64, 43, 21], ⟨789, true, (23201/200000)⟩⟩, ⟨.polynomial 17, [75, 87, 52, 97, 72, 91, 39], ⟨258, true, (4748/15625)⟩⟩, ⟨.polynomial 18, [4, 83, 1, 91, 56, 84, 18], ⟨17, true, (21181/200000)⟩⟩, ⟨.polynomial 19, [4, 6, 71, 87, 74, 0, 29], ⟨78, true, (128337/1000000)⟩⟩, ⟨.polynomial 20, [93, 76, 63, 17, 92, 77, 33], ⟨16, true, (2247/15625)⟩⟩, ⟨.polynomial 21, [4, 84, 58, 75, 59, 3, 27], ⟨378, true, (23013/200000)⟩⟩, ⟨.polynomial 22, [69, 99, 91, 84, 96, 78, 44], ⟨256, true, (123453/1000000)⟩⟩, ⟨.polynomial 23, [98, 77, 70, 10, 92, 84, 44], ⟨247, true, (140999/1000000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (140999/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨378, true, (23013/200000)⟩, ⟨16, true, (2247/15625)⟩, ⟨78, true, (128337/1000000)⟩, ⟨17, true, (21181/200000)⟩, ⟨258, true, (4748/15625)⟩, ⟨789, true, (23201/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 72, 14, 100, 89, 84, 29], ⟨39, true, (141393/500000)⟩⟩, ⟨.polynomial 25, [51, 85, 63, 77, 15, 74, 29], ⟨137, true, (3751/31250)⟩⟩, ⟨.polynomial 26, [23, 19, 82, 100, 103, 73, 38], ⟨46, true, (9341/62500)⟩⟩, ⟨.polynomial 27, [83, 68, 77, 73, 82, 70, 38], ⟨468, true, (153479/1000000)⟩⟩, ⟨.polynomial 28, [79, 69, 77, 71, 78, 2, 39], ⟨678, true, (9563/100000)⟩⟩, ⟨.polynomial 29, [18, 91, 77, 72, 20, 68, 34], ⟨369, true, (25379/250000)⟩⟩, ⟨.polynomial 30, [82, 68, 19, 91, 21, 8, 34], ⟨137, true, (6121/50000)⟩⟩, ⟨.polynomial 31, [110, 69, 85, 6, 98, 90, 33], ⟨27, true, (12991/125000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (12991/125000)⟩, ⟨137, true, (6121/50000)⟩, ⟨369, true, (25379/250000)⟩, ⟨678, true, (9563/100000)⟩, ⟨468, true, (153479/1000000)⟩, ⟨46, true, (9341/62500)⟩, ⟨137, true, (3751/31250)⟩, ⟨39, true, (141393/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [59, 91, 81, 22, 84, 70, 32], ⟨127, true, (188341/1000000)⟩⟩, ⟨.polynomial 33, [102, 60, 100, 18, 101, 63, 48], ⟨457, true, (23281/250000)⟩⟩, ⟨.polynomial 34, [97, 61, 88, 75, 95, 64, 39], ⟨357, true, (81217/500000)⟩⟩, ⟨.polynomial 35, [96, 24, 73, 87, 94, 62, 36], ⟨279, true, (185751/1000000)⟩⟩, ⟨.polynomial 36, [90, 25, 0, 66, 89, 63, 41], ⟨579, true, (55231/500000)⟩⟩, ⟨.polynomial 37, [89, 61, 26, 88, 28, 8, 41], ⟨167, true, (24063/250000)⟩⟩, ⟨.polynomial 38, [85, 102, 107, 77, 112, 10, 60], ⟨568, true, (87119/500000)⟩⟩, ⟨.polynomial 39, [7, 106, 93], ⟨25, true, (36241/125000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (36241/125000)⟩, ⟨568, true, (87119/500000)⟩, ⟨167, true, (24063/250000)⟩, ⟨579, true, (55231/500000)⟩, ⟨279, true, (185751/1000000)⟩, ⟨357, true, (81217/500000)⟩, ⟨457, true, (23281/250000)⟩, ⟨127, true, (188341/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (36241/125000)⟩, ⟨568, true, (87119/500000)⟩, ⟨167, true, (24063/250000)⟩, ⟨579, true, (55231/500000)⟩, ⟨279, true, (185751/1000000)⟩, ⟨357, true, (81217/500000)⟩, ⟨457, true, (23281/250000)⟩, ⟨127, true, (188341/1000000)⟩, ⟨27, true, (12991/125000)⟩, ⟨137, true, (6121/50000)⟩, ⟨369, true, (25379/250000)⟩, ⟨678, true, (9563/100000)⟩, ⟨468, true, (153479/1000000)⟩, ⟨46, true, (9341/62500)⟩, ⟨247, true, (140999/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨378, true, (23013/200000)⟩, ⟨16, true, (2247/15625)⟩, ⟨78, true, (128337/1000000)⟩, ⟨17, true, (21181/200000)⟩, ⟨489, true, (109679/1000000)⟩, ⟨148, true, (178449/1000000)⟩, ⟨147, true, (46767/500000)⟩, ⟨189, true, (2263/20000)⟩, ⟨139, true, (57373/500000)⟩, ⟨129, true, (3889/40000)⟩, ⟨356, true, (86639/500000)⟩, ⟨346, true, (31161/250000)⟩, ⟨358, true, (59993/500000)⟩, ⟨126, true, (173331/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 30, 31, 33, 34, 35, 36, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 83, 84, 85, 86, 87, 88, 90, 92, 94, 96, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 116, 117, 118, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [82, 13, 27], ⟨34, true, (3671/10000)⟩⟩, ⟨.polynomial 41, [50, 79, 6], ⟨37, false, (62047/100000)⟩⟩, ⟨.polynomial 42, [84, 19, 66], ⟨13, true, (20613/62500)⟩⟩, ⟨.polynomial 43, [82, 81, 9], ⟨45, true, (69781/250000)⟩⟩, ⟨.polynomial 44, [83, 23, 26], ⟨14, true, (292439/1000000)⟩⟩, ⟨.polynomial 45, [24, 23, 57], ⟨18, true, (163621/500000)⟩⟩, ⟨.polynomial 46, [81, 21, 32], ⟨235, true, (389731/1000000)⟩⟩, ⟨.polynomial 47, [82, 36, 71], ⟨123, true, (359331/1000000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (359331/1000000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨18, true, (163621/500000)⟩, ⟨14, true, (292439/1000000)⟩, ⟨45, true, (69781/250000)⟩, ⟨13, true, (20613/62500)⟩, ⟨37, false, (62047/100000)⟩, ⟨34, true, (3671/10000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [81, 78, 20], ⟨248, true, (339479/1000000)⟩⟩, ⟨.polynomial 49, [23, 13, 64], ⟨249, true, (1679/4000)⟩⟩, ⟨.polynomial 50, [25, 80, 11], ⟨258, true, (390691/1000000)⟩⟩, ⟨.polynomial 51, [83, 15, 14], ⟨259, true, (389213/1000000)⟩⟩, ⟨.polynomial 52, [41, 46, 82], ⟨168, false, (562171/1000000)⟩⟩, ⟨.polynomial 53, [20, 47, 65], ⟨278, false, (547161/1000000)⟩⟩, ⟨.polynomial 54, [19, 75, 17], ⟨359, true, (45737/125000)⟩⟩, ⟨.polynomial 55, [24, 31, 67], ⟨138, true, (66097/200000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (66097/200000)⟩, ⟨359, true, (45737/125000)⟩, ⟨278, false, (547161/1000000)⟩, ⟨168, false, (562171/1000000)⟩, ⟨259, true, (389213/1000000)⟩, ⟨258, true, (390691/1000000)⟩, ⟨249, true, (1679/4000)⟩, ⟨248, true, (339479/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [18, 68, 27], ⟨168, true, (142441/500000)⟩⟩, ⟨.polynomial 57, [98, 64], ⟨78, true, (29221/200000)⟩⟩, ⟨.polynomial 58, [15, 16], ⟨17, true, (32443/250000)⟩⟩, ⟨.polynomial 59, [4, 49], ⟨589, true, (16657/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 25, 98, 101, 97, 44, 73], ⟨179, true, (23827/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 85, 38, 103, 20, 88], ⟨346, true, (63277/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 86, 39, 104, 18, 90, 82], ⟨456, true, (36453/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [70, 85, 99, 105, 100, 47, 46], ⟨169, true, (25249/250000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (25249/250000)⟩, ⟨456, true, (36453/250000)⟩, ⟨346, true, (63277/500000)⟩, ⟨179, true, (23827/250000)⟩, ⟨589, true, (16657/125000)⟩, ⟨17, true, (32443/250000)⟩, ⟨78, true, (29221/200000)⟩, ⟨168, true, (142441/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [70, 46, 5, 103, 109, 97, 53], ⟨267, true, (25731/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [71, 47, 6, 104, 109, 16, 96], ⟨278, true, (170347/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [72, 48, 7, 105, 102, 38, 9], ⟨678, true, (12713/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [70, 79, 9, 8, 23, 87, 86], ⟨457, true, (121983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 6, 101, 103, 28, 111, 24], ⟨56, true, (169873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [70, 7, 102, 104, 115, 26, 24], ⟨16, true, (154563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 8, 103, 105, 38, 111, 109], ⟨67, true, (121347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 9, 104, 106, 103, 36, 3], ⟨567, true, (13361/125000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (13361/125000)⟩, ⟨67, true, (121347/1000000)⟩, ⟨16, true, (154563/1000000)⟩, ⟨56, true, (169873/500000)⟩, ⟨457, true, (121983/1000000)⟩, ⟨678, true, (12713/100000)⟩, ⟨278, true, (170347/500000)⟩, ⟨267, true, (25731/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [72, 96, 61, 107, 21, 60, 86], ⟨568, true, (91521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 97, 62, 108, 37, 94, 12], ⟨679, true, (106407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 56, 41, 48, 22, 92, 87], ⟨579, true, (24923/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [70, 0, 39, 107, 108, 12, 91], ⟨467, true, (129029/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [70, 88, 10, 43, 70], ⟨127, false, (49351/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [71, 89, 11, 44, 62, 70], ⟨279, false, (188843/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [72, 90, 12, 45, 112, 22], ⟨378, true, (7317/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [73, 91, 13, 46, 29, 96, 59], ⟨479, true, (133469/1000000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (133469/1000000)⟩, ⟨378, true, (7317/50000)⟩, ⟨279, false, (188843/500000)⟩, ⟨127, false, (49351/125000)⟩, ⟨467, true, (129029/1000000)⟩, ⟨579, true, (24923/200000)⟩, ⟨679, true, (106407/1000000)⟩, ⟨568, true, (91521/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨479, true, (133469/1000000)⟩, ⟨378, true, (7317/50000)⟩, ⟨279, false, (188843/500000)⟩, ⟨127, false, (49351/125000)⟩, ⟨467, true, (129029/1000000)⟩, ⟨679, true, (106407/1000000)⟩, ⟨568, true, (91521/500000)⟩, ⟨567, true, (13361/125000)⟩, ⟨67, true, (121347/1000000)⟩, ⟨16, true, (154563/1000000)⟩, ⟨56, true, (169873/500000)⟩, ⟨457, true, (121983/1000000)⟩, ⟨678, true, (12713/100000)⟩, ⟨278, true, (170347/500000)⟩, ⟨267, true, (25731/250000)⟩, ⟨169, true, (25249/250000)⟩, ⟨179, true, (23827/250000)⟩, ⟨589, true, (16657/125000)⟩, ⟨168, true, (142441/500000)⟩, ⟨359, true, (45737/125000)⟩, ⟨278, false, (547161/1000000)⟩, ⟨168, false, (562171/1000000)⟩, ⟨248, true, (339479/1000000)⟩, ⟨123, true, (359331/1000000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨18, true, (163621/500000)⟩, ⟨13, true, (20613/62500)⟩, ⟨279, true, (185751/1000000)⟩, ⟨127, true, (188341/1000000)⟩, ⟨137, true, (6121/50000)⟩, ⟨369, true, (25379/250000)⟩, ⟨247, true, (140999/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨148, true, (178449/1000000)⟩, ⟨189, true, (2263/20000)⟩, ⟨129, true, (3889/40000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 25, 26, 27, 31, 32, 33, 34, 37, 44, 47, 49, 50, 54, 55, 61, 63, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [40, 58, 13, 28, 72, 34], ⟨789, true, (124431/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [21, 13, 74, 15, 28, 73], ⟨269, true, (40529/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, true⟩, [39, 60, 3, 31, 56, 55], ⟨37, false, (106799/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 4,1, false⟩, [40, 61, 4, 32, 73, 36], ⟨147, true, (108283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,9, false⟩, [41, 62, 5, 33, 23, 63, 21], ⟨579, true, (69561/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [41, 4, 70, 6, 31, 30, 85], ⟨17, true, (34359/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [42, 5, 71, 7, 29, 80, 41], ⟨127, true, (46539/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [43, 6, 72, 8, 74, 25, 22], ⟨167, true, (61117/500000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (61117/500000)⟩, ⟨127, true, (46539/200000)⟩, ⟨17, true, (34359/200000)⟩, ⟨579, true, (69561/500000)⟩, ⟨147, true, (108283/1000000)⟩, ⟨37, false, (106799/200000)⟩, ⟨269, true, (40529/250000)⟩, ⟨789, true, (124431/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [29, 20, 66, 0, 95, 94, 93], ⟨27, true, (66721/500000)⟩⟩, ⟨.polynomial 60, [31, 66], ⟨48, true, (250883/1000000)⟩⟩, ⟨.polynomial 61, [76, 17], ⟨35, true, (353369/500000)⟩⟩, ⟨.polynomial 62, [25, 3], ⟨128, true, (91501/125000)⟩⟩, ⟨.polynomial 63, [26, 17], ⟨289, true, (716181/1000000)⟩⟩, ⟨.polynomial 64, [4, 94, 88], ⟨25, true, (159721/500000)⟩⟩, ⟨.polynomial 65, [98, 23, 81], ⟨13, true, (340563/1000000)⟩⟩, ⟨.polynomial 66, [99, 23, 81], ⟨37, true, (307347/1000000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (307347/1000000)⟩, ⟨13, true, (340563/1000000)⟩, ⟨25, true, (159721/500000)⟩, ⟨289, true, (716181/1000000)⟩, ⟨128, true, (91501/125000)⟩, ⟨35, true, (353369/500000)⟩, ⟨48, true, (250883/1000000)⟩, ⟨27, true, (66721/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [98, 97, 27], ⟨45, true, (307983/1000000)⟩⟩, ⟨.polynomial 68, [95, 31, 83], ⟨237, true, (72231/250000)⟩⟩, ⟨.polynomial 69, [96, 16, 48], ⟨239, true, (44579/125000)⟩⟩, ⟨.polynomial 70, [50, 46, 19], ⟨249, true, (460219/1000000)⟩⟩, ⟨.polynomial 71, [52, 93, 26], ⟨258, true, (79899/200000)⟩⟩, ⟨.polynomial 1, [61, 14, 79], ⟨278, false, (502807/1000000)⟩⟩, ⟨.polynomial 72, [51, 23, 80], ⟨138, true, (2261/6250)⟩⟩, ⟨.polynomial 73, [19, 27, 15], ⟨146, true, (179773/500000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (179773/500000)⟩, ⟨138, true, (2261/6250)⟩, ⟨278, false, (502807/1000000)⟩, ⟨258, true, (79899/200000)⟩, ⟨249, true, (460219/1000000)⟩, ⟨239, true, (44579/125000)⟩, ⟨237, true, (72231/250000)⟩, ⟨45, true, (307983/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [28, 24, 29], ⟨469, true, (73781/200000)⟩⟩, ⟨.polynomial 75, [32, 20, 30], ⟨569, true, (352417/1000000)⟩⟩, ⟨.polynomial 76, [19, 99, 14, 40, 4], ⟨126, true, (2411/12500)⟩⟩, ⟨.polynomial 6, [16, 94, 111, 95, 81], ⟨356, true, (87537/500000)⟩⟩, ⟨.polynomial 8, [115, 62, 108, 16, 77], ⟨129, true, (10441/100000)⟩⟩, ⟨.polynomial 9, [14, 88, 109, 97, 80], ⟨139, true, (30857/250000)⟩⟩, ⟨.polynomial 10, [18, 89, 1, 90, 73], ⟨189, true, (24003/200000)⟩⟩, ⟨.polynomial 77, [13, 30, 44, 96, 33], ⟨378, true, (179079/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (179079/1000000)⟩, ⟨189, true, (24003/200000)⟩, ⟨139, true, (30857/250000)⟩, ⟨129, true, (10441/100000)⟩, ⟨356, true, (87537/500000)⟩, ⟨126, true, (2411/12500)⟩, ⟨569, true, (352417/1000000)⟩, ⟨469, true, (73781/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [45, 48, 59, 90, 35], ⟨789, true, (125999/1000000)⟩⟩, ⟨.polynomial 79, [47, 0, 46, 38, 35], ⟨678, true, (130321/1000000)⟩⟩, ⟨.polynomial 14, [56, 94, 22, 97, 76], ⟨148, true, (102229/500000)⟩⟩, ⟨.polynomial 15, [57, 52, 22, 98, 77], ⟨489, true, (67781/500000)⟩⟩, ⟨.polynomial 19, [1, 27, 24, 118, 58, 30, 81], ⟨78, true, (175367/1000000)⟩⟩, ⟨.polynomial 22, [108, 123, 20, 115, 26, 113, 93], ⟨256, true, (128147/1000000)⟩⟩, ⟨.polynomial 80, [21, 51, 101, 29, 28, 113, 88], ⟨247, true, (160791/1000000)⟩⟩, ⟨.polynomial 81, [109, 112, 15, 116, 106, 61, 79], ⟨346, true, (137979/1000000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (137979/1000000)⟩, ⟨247, true, (160791/1000000)⟩, ⟨256, true, (128147/1000000)⟩, ⟨78, true, (175367/1000000)⟩, ⟨489, true, (67781/500000)⟩, ⟨148, true, (102229/500000)⟩, ⟨678, true, (130321/1000000)⟩, ⟨789, true, (125999/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨346, true, (137979/1000000)⟩, ⟨247, true, (160791/1000000)⟩, ⟨256, true, (128147/1000000)⟩, ⟨78, true, (175367/1000000)⟩, ⟨489, true, (67781/500000)⟩, ⟨678, true, (130321/1000000)⟩, ⟨378, true, (179079/1000000)⟩, ⟨189, true, (24003/200000)⟩, ⟨139, true, (30857/250000)⟩, ⟨129, true, (10441/100000)⟩, ⟨356, true, (87537/500000)⟩, ⟨126, true, (2411/12500)⟩, ⟨569, true, (352417/1000000)⟩, ⟨469, true, (73781/200000)⟩, ⟨138, true, (2261/6250)⟩, ⟨278, false, (502807/1000000)⟩, ⟨258, true, (79899/200000)⟩, ⟨249, true, (460219/1000000)⟩, ⟨239, true, (44579/125000)⟩, ⟨237, true, (72231/250000)⟩, ⟨45, true, (307983/1000000)⟩, ⟨37, true, (307347/1000000)⟩, ⟨13, true, (340563/1000000)⟩, ⟨25, true, (159721/500000)⟩, ⟨289, true, (716181/1000000)⟩, ⟨128, true, (91501/125000)⟩, ⟨35, true, (353369/500000)⟩, ⟨27, true, (66721/500000)⟩, ⟨167, true, (61117/500000)⟩, ⟨127, true, (46539/200000)⟩, ⟨17, true, (34359/200000)⟩, ⟨579, true, (69561/500000)⟩, ⟨37, false, (106799/200000)⟩, ⟨479, true, (133469/1000000)⟩, ⟨67, true, (121347/1000000)⟩, ⟨16, true, (154563/1000000)⟩, ⟨56, true, (169873/500000)⟩, ⟨457, true, (121983/1000000)⟩, ⟨278, true, (170347/500000)⟩, ⟨169, true, (25249/250000)⟩, ⟨179, true, (23827/250000)⟩, ⟨248, true, (339479/1000000)⟩, ⟨235, true, (389731/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 40, 48, 49, 50, 51, 53, 55, 56, 62, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [73, 24, 39, 81, 8, 78, 47], ⟨369, true, (105583/1000000)⟩⟩, ⟨.polynomial 27, [81, 15, 79, 77, 42, 74, 54], ⟨468, true, (86841/500000)⟩⟩, ⟨.polynomial 83, [4, 16, 80, 76, 18, 75, 55], ⟨568, true, (101023/500000)⟩⟩, ⟨.polynomial 30, [28, 74, 10, 22, 12, 9, 49], ⟨137, true, (69283/500000)⟩⟩, ⟨.polynomial 84, [45, 44, 8, 33, 21, 68, 50], ⟨147, true, (60869/500000)⟩⟩, ⟨.polynomial 34, [47, 69, 84, 19, 24, 71, 52], ⟨357, true, (23463/125000)⟩⟩, ⟨.polynomial 35, [25, 13, 77, 31, 24, 70, 50], ⟨279, true, (41369/200000)⟩⟩, ⟨.polynomial 44, [93, 37, 2], ⟨14, true, (386533/1000000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (386533/1000000)⟩, ⟨279, true, (41369/200000)⟩, ⟨357, true, (23463/125000)⟩, ⟨147, true, (60869/500000)⟩, ⟨137, true, (69283/500000)⟩, ⟨568, true, (101023/500000)⟩, ⟨468, true, (86841/500000)⟩, ⟨369, true, (105583/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [38, 11, 72], ⟨18, true, (220081/500000)⟩⟩, ⟨.polynomial 46, [91, 11, 19], ⟨235, true, (396221/1000000)⟩⟩, ⟨.polynomial 47, [92, 21, 83], ⟨123, true, (1184/3125)⟩⟩, ⟨.polynomial 48, [91, 89, 9], ⟨248, true, (179841/500000)⟩⟩, ⟨.polynomial 49, [13, 5, 45], ⟨249, true, (100221/200000)⟩⟩, ⟨.polynomial 50, [15, 91, 10], ⟨258, true, (423193/1000000)⟩⟩, ⟨.polynomial 51, [93, 7, 45], ⟨259, true, (438967/1000000)⟩⟩, ⟨.polynomial 52, [26, 62, 93], ⟨168, false, (271311/500000)⟩⟩]
def state16 : List Endpoint := [⟨168, false, (271311/500000)⟩, ⟨259, true, (438967/1000000)⟩, ⟨258, true, (423193/1000000)⟩, ⟨249, true, (100221/200000)⟩, ⟨248, true, (179841/500000)⟩, ⟨123, true, (1184/3125)⟩, ⟨235, true, (396221/1000000)⟩, ⟨18, true, (220081/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [54, 9, 62], ⟨789, false, (328931/1000000)⟩⟩, ⟨.polynomial 54, [11, 88, 48], ⟨359, true, (209913/500000)⟩⟩, ⟨.polynomial 55, [14, 24, 82], ⟨138, true, (82129/200000)⟩⟩, ⟨.polynomial 56, [47, 83, 24], ⟨168, true, (69111/200000)⟩⟩, ⟨.polynomial 59, [2, 63], ⟨589, true, (152897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 31, 57, 109, 105, 29, 86], ⟨169, true, (52401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 16, 107, 43, 106, 30, 87], ⟨179, true, (9623/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [83, 96, 58, 111, 110, 4], ⟨368, true, (24317/250000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (24317/250000)⟩, ⟨179, true, (9623/100000)⟩, ⟨169, true, (52401/500000)⟩, ⟨589, true, (152897/1000000)⟩, ⟨168, true, (69111/200000)⟩, ⟨138, true, (82129/200000)⟩, ⟨359, true, (209913/500000)⟩, ⟨789, false, (328931/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [56, 96, 58, 112, 44, 101, 61], ⟨456, true, (19357/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [83, 20, 55, 111, 115, 105, 36], ⟨267, true, (105339/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [84, 21, 56, 112, 115, 14, 51], ⟨278, true, (11043/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [85, 22, 57, 113, 110, 25, 7], ⟨678, true, (35653/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [84, 92, 31, 58, 48, 98, 97], ⟨457, true, (31687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [83, 29, 109, 111, 52, 55, 49], ⟨56, true, (73331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [84, 30, 110, 112, 57, 51, 116], ⟨67, true, (32929/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [85, 31, 111, 113, 110, 25, 2], ⟨567, true, (111127/1000000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (111127/1000000)⟩, ⟨67, true, (32929/250000)⟩, ⟨56, true, (73331/200000)⟩, ⟨457, true, (31687/250000)⟩, ⟨678, true, (35653/250000)⟩, ⟨278, true, (11043/31250)⟩, ⟨267, true, (105339/1000000)⟩, ⟨456, true, (19357/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (111127/1000000)⟩, ⟨67, true, (32929/250000)⟩, ⟨56, true, (73331/200000)⟩, ⟨457, true, (31687/250000)⟩, ⟨678, true, (35653/250000)⟩, ⟨278, true, (11043/31250)⟩, ⟨267, true, (105339/1000000)⟩, ⟨456, true, (19357/125000)⟩, ⟨368, true, (24317/250000)⟩, ⟨179, true, (9623/100000)⟩, ⟨169, true, (52401/500000)⟩, ⟨589, true, (152897/1000000)⟩, ⟨168, true, (69111/200000)⟩, ⟨138, true, (82129/200000)⟩, ⟨789, false, (328931/1000000)⟩, ⟨168, false, (271311/500000)⟩, ⟨259, true, (438967/1000000)⟩, ⟨258, true, (423193/1000000)⟩, ⟨249, true, (100221/200000)⟩, ⟨248, true, (179841/500000)⟩, ⟨123, true, (1184/3125)⟩, ⟨235, true, (396221/1000000)⟩, ⟨18, true, (220081/500000)⟩, ⟨14, true, (386533/1000000)⟩, ⟨279, true, (41369/200000)⟩, ⟨147, true, (60869/500000)⟩, ⟨137, true, (69283/500000)⟩, ⟨468, true, (86841/500000)⟩, ⟨369, true, (105583/1000000)⟩, ⟨247, true, (160791/1000000)⟩, ⟨256, true, (128147/1000000)⟩, ⟨489, true, (67781/500000)⟩, ⟨189, true, (24003/200000)⟩, ⟨129, true, (10441/100000)⟩, ⟨126, true, (2411/12500)⟩, ⟨569, true, (352417/1000000)⟩, ⟨469, true, (73781/200000)⟩, ⟨278, false, (502807/1000000)⟩, ⟨13, true, (340563/1000000)⟩, ⟨289, true, (716181/1000000)⟩, ⟨128, true, (91501/125000)⟩, ⟨127, true, (46539/200000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨38, false, (1903438731/3906250000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 36, 39, 41, 43, 44, 45, 47, 54, 56, 57, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 72, 34, 81, 24, 70, 9], ⟨679, true, (13689/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 26, 42, 30, 17, 68, 65], ⟨579, true, (7053/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [52, 29, 79, 81, 91, 25, 24], ⟨16, true, (36743/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [50, 1, 27, 81, 82, 10, 39], ⟨467, true, (144109/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,8, true⟩, [50, 16, 81, 38, 21, 69], ⟨568, true, (209773/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 0,3, true⟩, [51, 68, 10, 46, 95, 64, 63], ⟨37, false, (131647/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [52, 69, 11, 47, 52], ⟨127, false, (191063/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [53, 70, 12, 48, 40, 52], ⟨279, false, (359717/1000000)⟩⟩]
def state19 : List Endpoint := [⟨279, false, (359717/1000000)⟩, ⟨127, false, (191063/500000)⟩, ⟨37, false, (131647/250000)⟩, ⟨568, true, (209773/1000000)⟩, ⟨467, true, (144109/1000000)⟩, ⟨16, true, (36743/200000)⟩, ⟨579, true, (7053/50000)⟩, ⟨679, true, (13689/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [54, 71, 13, 49, 88, 21], ⟨378, true, (185589/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [55, 72, 14, 50, 27, 75, 40], ⟨479, true, (37691/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 8,9, false⟩, [56, 73, 15, 51, 49, 42], ⟨789, true, (131581/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [48, 15, 88, 17, 52, 51], ⟨126, true, (49099/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [49, 16, 89, 18, 36, 51], ⟨269, true, (188299/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, true⟩, [50, 17, 90, 19, 58, 27], ⟨689, false, (23663/40000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 5,1, false⟩, [57, 77, 5, 40, 87, 79], ⟨157, true, (2763/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [57, 4, 85, 6, 53, 37, 98], ⟨17, true, (192719/1000000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (192719/1000000)⟩, ⟨157, true, (2763/20000)⟩, ⟨689, false, (23663/40000)⟩, ⟨269, true, (188299/1000000)⟩, ⟨126, true, (49099/250000)⟩, ⟨789, true, (131581/1000000)⟩, ⟨479, true, (37691/250000)⟩, ⟨378, true, (185589/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [58, 5, 86, 7, 36, 56, 49], ⟨127, true, (249669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [59, 6, 87, 8, 89, 29, 27], ⟨167, true, (66239/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [33, 22, 81, 0, 107, 106, 105], ⟨27, true, (13841/100000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [34, 23, 82, 1, 70, 98, 38], ⟨247, false, (102109/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [35, 24, 83, 2, 84, 55, 31], ⟨579, true, (38021/250000)⟩⟩, ⟨.polynomial 61, [92, 21], ⟨35, true, (710977/1000000)⟩⟩, ⟨.polynomial 62, [28, 4], ⟨128, true, (744667/1000000)⟩⟩, ⟨.polynomial 63, [29, 22], ⟨289, true, (721701/1000000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (721701/1000000)⟩, ⟨128, true, (744667/1000000)⟩, ⟨35, true, (710977/1000000)⟩, ⟨579, true, (38021/250000)⟩, ⟨247, false, (102109/250000)⟩, ⟨27, true, (13841/100000)⟩, ⟨167, true, (66239/500000)⟩, ⟨127, true, (249669/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [5, 108, 102], ⟨25, true, (32441/100000)⟩⟩, ⟨.polynomial 65, [111, 22, 97], ⟨13, true, (73943/200000)⟩⟩, ⟨.polynomial 66, [112, 27, 97], ⟨37, true, (79429/250000)⟩⟩, ⟨.polynomial 86, [113, 109, 35], ⟨38, true, (70817/250000)⟩⟩, ⟨.polynomial 67, [113, 112, 31], ⟨45, true, (78187/250000)⟩⟩, ⟨.polynomial 87, [110, 17, 101], ⟨123, true, (95599/250000)⟩⟩, ⟨.polynomial 68, [111, 36, 101], ⟨237, true, (291339/1000000)⟩⟩, ⟨.polynomial 69, [112, 18, 59], ⟨239, true, (193441/500000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (193441/500000)⟩, ⟨237, true, (291339/1000000)⟩, ⟨123, true, (95599/250000)⟩, ⟨45, true, (78187/250000)⟩, ⟨38, true, (70817/250000)⟩, ⟨37, true, (79429/250000)⟩, ⟨13, true, (73943/200000)⟩, ⟨25, true, (32441/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [61, 56, 22], ⟨249, true, (324/625)⟩⟩, ⟨.polynomial 88, [111, 16, 18], ⟨125, true, (480819/1000000)⟩⟩, ⟨.polynomial 71, [64, 111, 29], ⟨258, true, (10773/25000)⟩⟩, ⟨.polynomial 1, [81, 18, 98], ⟨278, false, (485833/1000000)⟩⟩, ⟨.polynomial 72, [62, 27, 99], ⟨138, true, (83431/200000)⟩⟩, ⟨.polynomial 73, [62, 33, 19], ⟨146, true, (15933/40000)⟩⟩, ⟨.polynomial 74, [34, 28, 37], ⟨469, true, (80877/200000)⟩⟩, ⟨.polynomial 75, [39, 18, 38], ⟨569, true, (372723/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (372723/1000000)⟩, ⟨469, true, (80877/200000)⟩, ⟨146, true, (15933/40000)⟩, ⟨138, true, (83431/200000)⟩, ⟨278, false, (485833/1000000)⟩, ⟨258, true, (10773/25000)⟩, ⟨125, true, (480819/1000000)⟩, ⟨249, true, (324/625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨569, true, (372723/1000000)⟩, ⟨469, true, (80877/200000)⟩, ⟨146, true, (15933/40000)⟩, ⟨138, true, (83431/200000)⟩, ⟨278, false, (485833/1000000)⟩, ⟨258, true, (10773/25000)⟩, ⟨125, true, (480819/1000000)⟩, ⟨249, true, (324/625)⟩, ⟨239, true, (193441/500000)⟩, ⟨237, true, (291339/1000000)⟩, ⟨123, true, (95599/250000)⟩, ⟨45, true, (78187/250000)⟩, ⟨38, true, (70817/250000)⟩, ⟨37, true, (79429/250000)⟩, ⟨13, true, (73943/200000)⟩, ⟨25, true, (32441/100000)⟩, ⟨289, true, (721701/1000000)⟩, ⟨128, true, (744667/1000000)⟩, ⟨35, true, (710977/1000000)⟩, ⟨579, true, (38021/250000)⟩, ⟨247, false, (102109/250000)⟩, ⟨27, true, (13841/100000)⟩, ⟨167, true, (66239/500000)⟩, ⟨127, true, (249669/1000000)⟩, ⟨17, true, (192719/1000000)⟩, ⟨689, false, (23663/40000)⟩, ⟨479, true, (37691/250000)⟩, ⟨279, false, (359717/1000000)⟩, ⟨127, false, (191063/500000)⟩, ⟨37, false, (131647/250000)⟩, ⟨16, true, (36743/200000)⟩, ⟨679, true, (13689/125000)⟩, ⟨567, true, (111127/1000000)⟩, ⟨67, true, (32929/250000)⟩, ⟨56, true, (73331/200000)⟩, ⟨457, true, (31687/250000)⟩, ⟨678, true, (35653/250000)⟩, ⟨278, true, (11043/31250)⟩, ⟨267, true, (105339/1000000)⟩, ⟨179, true, (9623/100000)⟩, ⟨169, true, (52401/500000)⟩, ⟨589, true, (152897/1000000)⟩, ⟨248, true, (179841/500000)⟩, ⟨235, true, (396221/1000000)⟩, ⟨279, true, (41369/200000)⟩, ⟨137, true, (69283/500000)⟩, ⟨189, true, (24003/200000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 32, 33, 34, 37, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 59, 61, 64, 66, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 89, [22, 67, 36], ⟨168, true, (36809/100000)⟩⟩, ⟨.polynomial 76, [24, 82, 18, 39, 5], ⟨126, true, (52313/250000)⟩⟩, ⟨.polynomial 6, [20, 78, 92, 79, 65], ⟨356, true, (21959/125000)⟩⟩, ⟨.polynomial 90, [93, 6, 15, 79, 66], ⟨368, true, (24697/250000)⟩⟩, ⟨.polynomial 8, [97, 50, 91, 21, 64], ⟨129, true, (53411/500000)⟩⟩, ⟨.polynomial 91, [15, 44, 0, 50, 33], ⟨139, true, (135033/1000000)⟩⟩, ⟨.polynomial 92, [12, 73, 29, 75, 57], ⟨157, true, (143279/1000000)⟩⟩, ⟨.polynomial 10, [24, 75, 2, 76, 61], ⟨189, true, (30577/250000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (30577/250000)⟩, ⟨157, true, (143279/1000000)⟩, ⟨139, true, (135033/1000000)⟩, ⟨129, true, (53411/500000)⟩, ⟨368, true, (24697/250000)⟩, ⟨356, true, (21959/125000)⟩, ⟨126, true, (52313/250000)⟩, ⟨168, true, (36809/100000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 13, [17, 75, 45, 53, 36], ⟨378, true, (39809/200000)⟩⟩, ⟨.polynomial 78, [46, 48, 53, 76, 37], ⟨789, true, (13933/100000)⟩⟩, ⟨.polynomial 79, [48, 0, 47, 41, 37], ⟨678, true, (74191/500000)⟩⟩, ⟨.polynomial 14, [53, 80, 28, 83, 64], ⟨148, true, (106571/500000)⟩⟩, ⟨.polynomial 15, [54, 53, 28, 84, 65], ⟨489, true, (14801/100000)⟩⟩, ⟨.polynomial 93, [18, 12, 94, 82, 64], ⟨568, true, (224717/1000000)⟩⟩, ⟨.polynomial 19, [2, 35, 31, 103, 56, 38, 70], ⟨78, true, (191789/1000000)⟩⟩, ⟨.polynomial 22, [95, 107, 26, 100, 33, 98, 80], ⟨256, true, (129161/1000000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (129161/1000000)⟩, ⟨78, true, (191789/1000000)⟩, ⟨568, true, (224717/1000000)⟩, ⟨489, true, (14801/100000)⟩, ⟨148, true, (106571/500000)⟩, ⟨678, true, (74191/500000)⟩, ⟨789, true, (13933/100000)⟩, ⟨378, true, (39809/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 94, [88, 60, 3, 98, 87, 53, 36], ⟨589, true, (80631/500000)⟩⟩, ⟨.polynomial 81, [96, 98, 19, 101, 93, 59, 68], ⟨346, true, (723/5000)⟩⟩, ⟨.polynomial 30, [35, 92, 10, 27, 13, 9, 68], ⟨137, true, (143929/1000000)⟩⟩, ⟨.polynomial 95, [7, 101, 36, 54, 61, 12, 75], ⟨578, true, (18913/100000)⟩⟩, ⟨.polynomial 84, [62, 59, 7, 43, 27, 87, 70], ⟨147, true, (68329/500000)⟩⟩, ⟨.polynomial 34, [64, 88, 103, 24, 30, 90, 72], ⟨357, true, (97757/500000)⟩⟩, ⟨.polynomial 35, [31, 14, 96, 39, 30, 89, 70], ⟨279, true, (26797/125000)⟩⟩, ⟨.polynomial 96, [90, 23, 3, 63, 92, 54, 48], ⟨157, true, (73481/500000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (73481/500000)⟩, ⟨279, true, (26797/125000)⟩, ⟨357, true, (97757/500000)⟩, ⟨147, true, (68329/500000)⟩, ⟨578, true, (18913/100000)⟩, ⟨137, true, (143929/1000000)⟩, ⟨346, true, (723/5000)⟩, ⟨589, true, (80631/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 97, [107, 14, 105, 50, 66, 55, 51], ⟨468, true, (184501/1000000)⟩⟩, ⟨.polynomial 98, [115, 111, 21], ⟨38, true, (71197/250000)⟩⟩, ⟨.polynomial 45, [50, 11, 93], ⟨18, true, (119377/250000)⟩⟩, ⟨.polynomial 46, [112, 11, 24], ⟨235, true, (397833/1000000)⟩⟩, ⟨.polynomial 47, [113, 26, 104], ⟨123, true, (98813/250000)⟩⟩, ⟨.polynomial 48, [112, 110, 4], ⟨248, true, (370501/1000000)⟩⟩, ⟨.polynomial 50, [14, 111, 16], ⟨258, true, (223439/500000)⟩⟩, ⟨.polynomial 52, [29, 82, 112], ⟨168, false, (421/800)⟩⟩]
def state27 : List Endpoint := [⟨168, false, (421/800)⟩, ⟨258, true, (223439/500000)⟩, ⟨248, true, (370501/1000000)⟩, ⟨123, true, (98813/250000)⟩, ⟨235, true, (397833/1000000)⟩, ⟨18, true, (119377/250000)⟩, ⟨38, true, (71197/250000)⟩, ⟨468, true, (184501/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [69, 9, 82], ⟨789, false, (154359/500000)⟩⟩, ⟨.polynomial 55, [14, 24, 100], ⟨138, true, (217987/500000)⟩⟩, ⟨.polynomial 99, [10, 66, 56], ⟨156, true, (390567/1000000)⟩⟩, ⟨.polynomial 56, [57, 102, 24], ⟨168, true, (18693/50000)⟩⟩, ⟨.polynomial 100, [6, 40], ⟨478, true, (97273/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 34, 71, 127, 124, 31, 105], ⟨169, true, (22119/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [102, 16, 126, 51, 125, 32, 106], ⟨179, true, (48731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [102, 115, 69, 129, 13, 5], ⟨368, true, (101657/1000000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (101657/1000000)⟩, ⟨179, true, (48731/500000)⟩, ⟨169, true, (22119/200000)⟩, ⟨478, true, (97273/500000)⟩, ⟨168, true, (18693/50000)⟩, ⟨156, true, (390567/1000000)⟩, ⟨138, true, (217987/500000)⟩, ⟨789, false, (154359/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨368, true, (101657/1000000)⟩, ⟨179, true, (48731/500000)⟩, ⟨169, true, (22119/200000)⟩, ⟨478, true, (97273/500000)⟩, ⟨168, true, (18693/50000)⟩, ⟨156, true, (390567/1000000)⟩, ⟨138, true, (217987/500000)⟩, ⟨789, false, (154359/500000)⟩, ⟨168, false, (421/800)⟩, ⟨258, true, (223439/500000)⟩, ⟨248, true, (370501/1000000)⟩, ⟨123, true, (98813/250000)⟩, ⟨235, true, (397833/1000000)⟩, ⟨18, true, (119377/250000)⟩, ⟨468, true, (184501/1000000)⟩, ⟨279, true, (26797/125000)⟩, ⟨357, true, (97757/500000)⟩, ⟨147, true, (68329/500000)⟩, ⟨137, true, (143929/1000000)⟩, ⟨346, true, (723/5000)⟩, ⟨589, true, (80631/500000)⟩, ⟨256, true, (129161/1000000)⟩, ⟨78, true, (191789/1000000)⟩, ⟨489, true, (14801/100000)⟩, ⟨148, true, (106571/500000)⟩, ⟨789, true, (13933/100000)⟩, ⟨189, true, (30577/250000)⟩, ⟨129, true, (53411/500000)⟩, ⟨126, true, (52313/250000)⟩, ⟨569, true, (372723/1000000)⟩, ⟨469, true, (80877/200000)⟩, ⟨278, false, (485833/1000000)⟩, ⟨45, true, (78187/250000)⟩, ⟨37, true, (79429/250000)⟩, ⟨13, true, (73943/200000)⟩, ⟨25, true, (32441/100000)⟩, ⟨128, true, (744667/1000000)⟩, ⟨35, true, (710977/1000000)⟩, ⟨579, true, (38021/250000)⟩, ⟨27, true, (13841/100000)⟩, ⟨127, true, (249669/1000000)⟩, ⟨17, true, (192719/1000000)⟩, ⟨37, false, (131647/250000)⟩, ⟨67, true, (32929/250000)⟩, ⟨457, true, (31687/250000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4954537663/40000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 30, 32, 35, 38, 40, 41, 44, 51, 53, 54, 55, 57, 58, 59, 61, 63, 64, 69, 73, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [42, 73, 43, 88, 32, 78, 44], ⟨456, true, (157881/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 18, 42, 88, 91, 82, 29], ⟨267, true, (107361/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [62, 19, 43, 89, 91, 12, 38], ⟨278, true, (22497/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [63, 20, 44, 90, 87, 17, 7], ⟨678, true, (151121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 7, 4,5, false⟩, [62, 69, 26, 45, 36, 75, 74], ⟨457, true, (12801/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 24, 86, 88, 40, 42, 37], ⟨56, true, (74301/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 25, 87, 89, 45, 39, 93], ⟨67, true, (33669/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 26, 88, 90, 87, 23, 2], ⟨567, true, (112407/1000000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (112407/1000000)⟩, ⟨67, true, (33669/250000)⟩, ⟨56, true, (74301/200000)⟩, ⟨457, true, (12801/100000)⟩, ⟨678, true, (151121/1000000)⟩, ⟨278, true, (22497/62500)⟩, ⟨267, true, (107361/1000000)⟩, ⟨456, true, (157881/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 82, 36, 91, 23, 80, 9], ⟨679, true, (27687/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [59, 47, 24, 89, 90, 8, 39], ⟨467, true, (18747/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [59, 14, 89, 38, 59], ⟨126, false, (180821/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [60, 15, 90, 39, 21, 35], ⟨468, true, (191113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,8, true⟩, [61, 16, 91, 40, 21, 79], ⟨568, true, (234919/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [62, 78, 10, 53, 62], ⟨127, false, (7511/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [63, 79, 11, 54, 41, 62], ⟨279, false, (87721/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,1, false⟩, [64, 80, 12, 55, 26, 61], ⟨137, false, (253489/1000000)⟩⟩]
def state30 : List Endpoint := [⟨137, false, (253489/1000000)⟩, ⟨279, false, (87721/250000)⟩, ⟨127, false, (7511/20000)⟩, ⟨568, true, (234919/1000000)⟩, ⟨468, true, (191113/1000000)⟩, ⟨126, false, (180821/500000)⟩, ⟨467, true, (18747/125000)⟩, ⟨679, true, (27687/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [65, 81, 13, 56, 98, 22], ⟨378, true, (199853/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [48, 13, 96, 15, 108, 58, 30], ⟨16, true, (98529/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [49, 14, 97, 16, 58, 54], ⟨126, true, (212351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, true⟩, [50, 15, 98, 17, 67, 26], ⟨689, false, (71763/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [65, 45, 92, 3, 54, 33, 105], ⟨17, true, (207253/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [66, 46, 93, 4, 32, 57, 48], ⟨127, true, (259807/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [67, 47, 94, 5, 96, 26, 24], ⟨167, true, (34641/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [31, 19, 88, 0, 114, 113, 112], ⟨27, true, (70987/500000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (70987/500000)⟩, ⟨167, true, (34641/250000)⟩, ⟨127, true, (259807/1000000)⟩, ⟨17, true, (207253/1000000)⟩, ⟨689, false, (71763/125000)⟩, ⟨126, true, (212351/1000000)⟩, ⟨16, true, (98529/500000)⟩, ⟨378, true, (199853/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 0,8, true⟩, [32, 20, 89, 1, 82, 108], ⟨78, false, (50639/125000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [33, 21, 90, 2, 79, 106, 35], ⟨247, false, (376737/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [34, 22, 91, 3, 94, 56, 49], ⟨479, true, (10157/62500)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,1, false⟩, [35, 23, 92, 4, 32, 94], ⟨157, true, (147053/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [36, 24, 93, 5, 94, 57, 48], ⟨579, true, (80203/500000)⟩⟩, ⟨.polynomial 61, [102, 21], ⟨35, true, (712257/1000000)⟩⟩, ⟨.polynomial 62, [28, 7], ⟨128, true, (30111/40000)⟩⟩, ⟨.polynomial 63, [29, 22], ⟨289, true, (724959/1000000)⟩⟩]
def state32 : List Endpoint := [⟨289, true, (724959/1000000)⟩, ⟨128, true, (30111/40000)⟩, ⟨35, true, (712257/1000000)⟩, ⟨579, true, (80203/500000)⟩, ⟨157, true, (147053/1000000)⟩, ⟨479, true, (10157/62500)⟩, ⟨247, false, (376737/1000000)⟩, ⟨78, false, (50639/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨289, true, (724959/1000000)⟩, ⟨128, true, (30111/40000)⟩, ⟨35, true, (712257/1000000)⟩, ⟨579, true, (80203/500000)⟩, ⟨157, true, (147053/1000000)⟩, ⟨479, true, (10157/62500)⟩, ⟨247, false, (376737/1000000)⟩, ⟨78, false, (50639/125000)⟩, ⟨27, true, (70987/500000)⟩, ⟨167, true, (34641/250000)⟩, ⟨127, true, (259807/1000000)⟩, ⟨17, true, (207253/1000000)⟩, ⟨689, false, (71763/125000)⟩, ⟨126, true, (212351/1000000)⟩, ⟨16, true, (98529/500000)⟩, ⟨378, true, (199853/1000000)⟩, ⟨137, false, (253489/1000000)⟩, ⟨279, false, (87721/250000)⟩, ⟨127, false, (7511/20000)⟩, ⟨568, true, (234919/1000000)⟩, ⟨468, true, (191113/1000000)⟩, ⟨126, false, (180821/500000)⟩, ⟨467, true, (18747/125000)⟩, ⟨679, true, (27687/250000)⟩, ⟨567, true, (112407/1000000)⟩, ⟨67, true, (33669/250000)⟩, ⟨56, true, (74301/200000)⟩, ⟨457, true, (12801/100000)⟩, ⟨678, true, (151121/1000000)⟩, ⟨278, true, (22497/62500)⟩, ⟨267, true, (107361/1000000)⟩, ⟨368, true, (101657/1000000)⟩, ⟨179, true, (48731/500000)⟩, ⟨169, true, (22119/200000)⟩, ⟨478, true, (97273/500000)⟩, ⟨235, true, (397833/1000000)⟩, ⟨279, true, (26797/125000)⟩, ⟨147, true, (68329/500000)⟩, ⟨137, true, (143929/1000000)⟩, ⟨589, true, (80631/500000)⟩, ⟨256, true, (129161/1000000)⟩, ⟨789, true, (13933/100000)⟩, ⟨189, true, (30577/250000)⟩, ⟨129, true, (53411/500000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106037/200000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 44, 47, 49, 50, 52, 53, 57, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [8, 83, 77], ⟨25, true, (163987/500000)⟩⟩, ⟨.polynomial 65, [86, 15, 72], ⟨13, true, (191529/500000)⟩⟩, ⟨.polynomial 66, [87, 27, 72], ⟨37, true, (80169/250000)⟩⟩, ⟨.polynomial 86, [88, 84, 34], ⟨38, true, (287657/1000000)⟩⟩, ⟨.polynomial 67, [88, 87, 31], ⟨45, true, (31401/100000)⟩⟩, ⟨.polynomial 87, [85, 18, 76], ⟨123, true, (398351/1000000)⟩⟩, ⟨.polynomial 68, [86, 36, 76], ⟨237, true, (293361/1000000)⟩⟩, ⟨.polynomial 101, [85, 83, 27], ⟨248, true, (377113/1000000)⟩⟩]
def state33 : List Endpoint := [⟨248, true, (377113/1000000)⟩, ⟨237, true, (293361/1000000)⟩, ⟨123, true, (398351/1000000)⟩, ⟨45, true, (31401/100000)⟩, ⟨38, true, (287657/1000000)⟩, ⟨37, true, (80169/250000)⟩, ⟨13, true, (191529/500000)⟩, ⟨25, true, (163987/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [48, 84, 27], ⟨258, true, (11427/25000)⟩⟩, ⟨.polynomial 102, [57, 22, 85], ⟨168, false, (523151/1000000)⟩⟩, ⟨.polynomial 1, [58, 20, 74], ⟨278, false, (95139/200000)⟩⟩, ⟨.polynomial 103, [0, 41, 87], ⟨678, false, (137667/500000)⟩⟩, ⟨.polynomial 72, [50, 27, 76], ⟨138, true, (218391/500000)⟩⟩, ⟨.polynomial 73, [50, 35, 22], ⟨146, true, (212599/500000)⟩⟩, ⟨.polynomial 74, [36, 19, 37], ⟨469, true, (105809/250000)⟩⟩, ⟨.polynomial 104, [19, 39, 24], ⟨156, true, (49753/125000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (49753/125000)⟩, ⟨469, true, (105809/250000)⟩, ⟨146, true, (212599/500000)⟩, ⟨138, true, (218391/500000)⟩, ⟨678, false, (137667/500000)⟩, ⟨278, false, (95139/200000)⟩, ⟨168, false, (523151/1000000)⟩, ⟨258, true, (11427/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 75, [40, 19, 39], ⟨569, true, (383561/1000000)⟩⟩, ⟨.polynomial 89, [26, 81, 45], ⟨168, true, (76537/200000)⟩⟩, ⟨.polynomial 105, [106, 18, 104, 61, 66], ⟨29, true, (117349/1000000)⟩⟩, ⟨.polynomial 76, [29, 95, 20, 49, 8], ⟨126, true, (220689/1000000)⟩⟩, ⟨.polynomial 106, [50, 20, 96, 56, 9], ⟨269, true, (205529/1000000)⟩⟩, ⟨.polynomial 6, [23, 92, 106, 93, 81], ⟨356, true, (175853/1000000)⟩⟩, ⟨.polynomial 90, [107, 9, 18, 93, 82], ⟨368, true, (3193/31250)⟩⟩, ⟨.polynomial 8, [111, 65, 105, 24, 80], ⟨129, true, (54053/500000)⟩⟩]
def state35 : List Endpoint := [⟨129, true, (54053/500000)⟩, ⟨368, true, (3193/31250)⟩, ⟨356, true, (175853/1000000)⟩, ⟨269, true, (205529/1000000)⟩, ⟨126, true, (220689/1000000)⟩, ⟨29, true, (117349/1000000)⟩, ⟨168, true, (76537/200000)⟩, ⟨569, true, (383561/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 91, [18, 56, 0, 62, 42], ⟨139, true, (14481/100000)⟩⟩, ⟨.polynomial 10, [26, 90, 1, 91, 76], ⟨189, true, (123683/1000000)⟩⟩, ⟨.polynomial 107, [10, 90, 92, 35, 16], ⟨157, true, (597/4000)⟩⟩, ⟨.polynomial 108, [105, 9, 103, 13, 48], ⟨468, true, (41551/200000)⟩⟩, ⟨.polynomial 109, [25, 60, 39, 97, 44], ⟨79, true, (199331/1000000)⟩⟩, ⟨.polynomial 110, [22, 61, 39, 98, 46], ⟨137, true, (18793/125000)⟩⟩, ⟨.polynomial 77, [23, 71, 59, 99, 47], ⟨378, true, (52973/250000)⟩⟩, ⟨.polynomial 111, [61, 95, 60, 40, 49], ⟨678, true, (31879/200000)⟩⟩]
def state36 : List Endpoint := [⟨678, true, (31879/200000)⟩, ⟨378, true, (52973/250000)⟩, ⟨137, true, (18793/125000)⟩, ⟨79, true, (199331/1000000)⟩, ⟨468, true, (41551/200000)⟩, ⟨157, true, (597/4000)⟩, ⟨189, true, (123683/1000000)⟩, ⟨139, true, (14481/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 78, [61, 64, 68, 96, 50], ⟨789, true, (146501/1000000)⟩⟩, ⟨.polynomial 112, [55, 97, 67, 42, 21], ⟨147, true, (37141/250000)⟩⟩, ⟨.polynomial 14, [26, 100, 35, 102, 84], ⟨148, true, (220317/1000000)⟩⟩, ⟨.polynomial 15, [27, 74, 35, 103, 85], ⟨489, true, (155431/1000000)⟩⟩, ⟨.polynomial 93, [27, 18, 112, 102, 84], ⟨568, true, (244391/1000000)⟩⟩, ⟨.polynomial 113, [105, 45, 28, 121, 29, 120, 44], ⟨245, true, (112047/500000)⟩⟩, ⟨.polynomial 19, [3, 46, 39, 122, 30, 49, 91], ⟨78, true, (204767/1000000)⟩⟩, ⟨.polynomial 22, [114, 126, 34, 119, 41, 117, 101], ⟨256, true, (129447/1000000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (129447/1000000)⟩, ⟨78, true, (204767/1000000)⟩, ⟨245, true, (112047/500000)⟩, ⟨568, true, (244391/1000000)⟩, ⟨489, true, (155431/1000000)⟩, ⟨148, true, (220317/1000000)⟩, ⟨147, true, (37141/250000)⟩, ⟨789, true, (146501/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 94, [108, 76, 4, 117, 107, 69, 46], ⟨589, true, (36029/200000)⟩⟩, ⟨.polynomial 81, [115, 117, 27, 120, 112, 33, 89], ⟨346, true, (149573/1000000)⟩⟩, ⟨.polynomial 82, [113, 42, 75, 121, 17, 118, 90], ⟨369, true, (55023/500000)⟩⟩, ⟨.polynomial 95, [8, 120, 44, 70, 35, 16, 96], ⟨578, true, (3087/15625)⟩⟩, ⟨.polynomial 34, [79, 108, 121, 31, 37, 110, 92], ⟨357, true, (99311/500000)⟩⟩, ⟨.polynomial 114, [75, 19, 68, 46, 24, 109, 35], ⟨279, true, (55319/250000)⟩⟩, ⟨.polynomial 96, [110, 29, 2, 79, 112, 69, 58], ⟨157, true, (157361/1000000)⟩⟩, ⟨.polynomial 98, [132, 128, 24], ⟨38, true, (18011/62500)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (18011/62500)⟩, ⟨157, true, (157361/1000000)⟩, ⟨279, true, (55319/250000)⟩, ⟨357, true, (99311/500000)⟩, ⟨578, true, (3087/15625)⟩, ⟨369, true, (55023/500000)⟩, ⟨346, true, (149573/1000000)⟩, ⟨589, true, (36029/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨38, true, (18011/62500)⟩, ⟨157, true, (157361/1000000)⟩, ⟨279, true, (55319/250000)⟩, ⟨357, true, (99311/500000)⟩, ⟨369, true, (55023/500000)⟩, ⟨346, true, (149573/1000000)⟩, ⟨589, true, (36029/200000)⟩, ⟨256, true, (129447/1000000)⟩, ⟨78, true, (204767/1000000)⟩, ⟨245, true, (112047/500000)⟩, ⟨568, true, (244391/1000000)⟩, ⟨148, true, (220317/1000000)⟩, ⟨147, true, (37141/250000)⟩, ⟨789, true, (146501/1000000)⟩, ⟨678, true, (31879/200000)⟩, ⟨378, true, (52973/250000)⟩, ⟨137, true, (18793/125000)⟩, ⟨79, true, (199331/1000000)⟩, ⟨468, true, (41551/200000)⟩, ⟨189, true, (123683/1000000)⟩, ⟨139, true, (14481/100000)⟩, ⟨129, true, (54053/500000)⟩, ⟨356, true, (175853/1000000)⟩, ⟨126, true, (220689/1000000)⟩, ⟨29, true, (117349/1000000)⟩, ⟨569, true, (383561/1000000)⟩, ⟨469, true, (105809/250000)⟩, ⟨278, false, (95139/200000)⟩, ⟨45, true, (31401/100000)⟩, ⟨37, true, (80169/250000)⟩, ⟨13, true, (191529/500000)⟩, ⟨25, true, (163987/500000)⟩, ⟨128, true, (30111/40000)⟩, ⟨35, true, (712257/1000000)⟩, ⟨579, true, (80203/500000)⟩, ⟨27, true, (70987/500000)⟩, ⟨167, true, (34641/250000)⟩, ⟨127, true, (259807/1000000)⟩, ⟨17, true, (207253/1000000)⟩, ⟨16, true, (98529/500000)⟩, ⟨56, true, (74301/200000)⟩, ⟨278, true, (22497/62500)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨138, false, (657101544329/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 28, 29, 31, 33, 37, 43, 45, 46, 47, 49, 50, 51, 56, 57, 58, 59, 62, 74, 77, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [38, 8, 62], ⟨18, true, (25251/50000)⟩⟩, ⟨.polynomial 115, [9, 18, 14], ⟨89, true, (550599/1000000)⟩⟩, ⟨.polynomial 46, [79, 9, 24], ⟨235, true, (3983/10000)⟩⟩, ⟨.polynomial 47, [80, 26, 72], ⟨123, true, (406689/1000000)⟩⟩, ⟨.polynomial 48, [79, 77, 22], ⟨248, true, (78751/200000)⟩⟩, ⟨.polynomial 50, [12, 78, 15], ⟨258, true, (233419/500000)⟩⟩, ⟨.polynomial 52, [29, 52, 79], ⟨168, false, (514813/1000000)⟩⟩, ⟨.polynomial 85, [48, 9, 20], ⟨289, true, (727729/1000000)⟩⟩]
def state39 : List Endpoint := [⟨289, true, (727729/1000000)⟩, ⟨168, false, (514813/1000000)⟩, ⟨258, true, (233419/500000)⟩, ⟨248, true, (78751/200000)⟩, ⟨123, true, (406689/1000000)⟩, ⟨235, true, (3983/10000)⟩, ⟨89, true, (550599/1000000)⟩, ⟨18, true, (25251/50000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 55, [24, 23, 70], ⟨138, true, (113809/250000)⟩⟩, ⟨.polynomial 56, [45, 71, 23], ⟨168, true, (390959/1000000)⟩⟩, ⟨.polynomial 100, [5, 37], ⟨478, true, (105329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 84, 89, 95, 39, 20, 77], ⟨456, true, (80419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 34, 52, 94, 91, 32, 75], ⟨169, true, (57487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 16, 93, 42, 92, 33, 76], ⟨179, true, (197/2000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,8, false⟩, [72, 83, 53, 96, 14, 5], ⟨368, true, (26213/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [72, 27, 53, 96, 99, 90, 38], ⟨267, true, (54387/500000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (54387/500000)⟩, ⟨368, true, (26213/250000)⟩, ⟨179, true, (197/2000)⟩, ⟨169, true, (57487/500000)⟩, ⟨456, true, (80419/500000)⟩, ⟨478, true, (105329/500000)⟩, ⟨168, true, (390959/1000000)⟩, ⟨138, true, (113809/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [73, 28, 54, 97, 99, 11, 48], ⟨278, true, (184561/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [74, 29, 55, 98, 95, 35, 7], ⟨678, true, (80701/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 31, 35, 26, 46, 84, 83], ⟨457, true, (129959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 24, 94, 96, 50, 52, 47], ⟨56, true, (18669/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [73, 25, 95, 97, 55, 49, 101], ⟨67, true, (27249/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 26, 96, 98, 95, 24, 2], ⟨567, true, (113121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 91, 45, 99, 24, 89, 8], ⟨679, true, (111867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [70, 57, 25, 97, 98, 11, 49], ⟨467, true, (153771/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (153771/1000000)⟩, ⟨679, true, (111867/1000000)⟩, ⟨567, true, (113121/1000000)⟩, ⟨67, true, (27249/200000)⟩, ⟨56, true, (18669/50000)⟩, ⟨457, true, (129959/1000000)⟩, ⟨678, true, (80701/500000)⟩, ⟨278, true, (184561/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [70, 14, 97, 47, 70], ⟨126, false, (344543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [71, 15, 98, 48, 20, 36], ⟨468, true, (105269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,8, true⟩, [72, 16, 99, 49, 20, 90], ⟨568, true, (6339/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [73, 89, 10, 64, 73], ⟨127, false, (18319/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [74, 90, 11, 65, 49, 73], ⟨279, false, (84857/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,1, false⟩, [75, 91, 12, 66, 25, 72], ⟨137, false, (244933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [76, 92, 13, 67, 106, 21], ⟨378, true, (10663/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [58, 13, 104, 15, 116, 69, 30], ⟨16, true, (4191/20000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (4191/20000)⟩, ⟨378, true, (10663/50000)⟩, ⟨137, false, (244933/1000000)⟩, ⟨279, false, (84857/250000)⟩, ⟨127, false, (18319/50000)⟩, ⟨568, true, (6339/25000)⟩, ⟨468, true, (105269/500000)⟩, ⟨126, false, (344543/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,9, true⟩, [59, 14, 105, 16, 56, 49, 30], ⟨69, true, (46489/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [60, 15, 106, 17, 70, 65], ⟨126, true, (8917/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [61, 16, 107, 18, 36, 26], ⟨269, true, (41933/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [77, 48, 102, 4, 65, 34, 114], ⟨17, true, (217243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [78, 49, 103, 5, 32, 68, 57], ⟨127, true, (267533/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [79, 50, 104, 6, 106, 27, 24], ⟨167, true, (142807/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [31, 20, 100, 0, 123, 122, 121], ⟨27, true, (28919/200000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,8, true⟩, [32, 21, 101, 1, 94, 117], ⟨78, false, (24449/62500)⟩⟩]
def state43 : List Endpoint := [⟨78, false, (24449/62500)⟩, ⟨27, true, (28919/200000)⟩, ⟨167, true, (142807/1000000)⟩, ⟨127, true, (267533/1000000)⟩, ⟨17, true, (217243/1000000)⟩, ⟨269, true, (41933/200000)⟩, ⟨126, true, (8917/40000)⟩, ⟨69, true, (46489/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, false, (24449/62500)⟩, ⟨27, true, (28919/200000)⟩, ⟨167, true, (142807/1000000)⟩, ⟨127, true, (267533/1000000)⟩, ⟨17, true, (217243/1000000)⟩, ⟨269, true, (41933/200000)⟩, ⟨126, true, (8917/40000)⟩, ⟨69, true, (46489/200000)⟩, ⟨16, true, (4191/20000)⟩, ⟨378, true, (10663/50000)⟩, ⟨137, false, (244933/1000000)⟩, ⟨279, false, (84857/250000)⟩, ⟨127, false, (18319/50000)⟩, ⟨568, true, (6339/25000)⟩, ⟨468, true, (105269/500000)⟩, ⟨126, false, (344543/1000000)⟩, ⟨467, true, (153771/1000000)⟩, ⟨679, true, (111867/1000000)⟩, ⟨567, true, (113121/1000000)⟩, ⟨67, true, (27249/200000)⟩, ⟨56, true, (18669/50000)⟩, ⟨457, true, (129959/1000000)⟩, ⟨678, true, (80701/500000)⟩, ⟨278, true, (184561/500000)⟩, ⟨267, true, (54387/500000)⟩, ⟨368, true, (26213/250000)⟩, ⟨179, true, (197/2000)⟩, ⟨169, true, (57487/500000)⟩, ⟨478, true, (105329/500000)⟩, ⟨168, false, (514813/1000000)⟩, ⟨248, true, (78751/200000)⟩, ⟨235, true, (3983/10000)⟩, ⟨157, true, (157361/1000000)⟩, ⟨279, true, (55319/250000)⟩, ⟨369, true, (55023/500000)⟩, ⟨589, true, (36029/200000)⟩, ⟨256, true, (129447/1000000)⟩, ⟨78, true, (204767/1000000)⟩, ⟨147, true, (37141/250000)⟩, ⟨789, true, (146501/1000000)⟩, ⟨137, true, (18793/125000)⟩, ⟨189, true, (123683/1000000)⟩, ⟨569, true, (383561/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 33, 35, 37, 41, 42, 44, 46, 47, 48, 52, 53, 56, 59, 65, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [29, 22, 62, 2, 51, 75, 30], ⟨247, false, (348911/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 5,9, false⟩, [30, 23, 63, 3, 64, 43, 36], ⟨579, true, (84831/500000)⟩⟩, ⟨.polynomial 61, [70, 20], ⟨35, true, (712971/1000000)⟩⟩, ⟨.polynomial 62, [27, 5], ⟨128, true, (758431/1000000)⟩⟩, ⟨.polynomial 64, [5, 84, 78], ⟨25, true, (66119/200000)⟩⟩, ⟨.polynomial 65, [87, 13, 74], ⟨13, true, (7911/20000)⟩⟩, ⟨.polynomial 66, [88, 25, 74], ⟨37, true, (64449/200000)⟩⟩, ⟨.polynomial 86, [89, 85, 32], ⟨38, true, (72713/250000)⟩⟩]
def state44 : List Endpoint := [⟨38, true, (72713/250000)⟩, ⟨37, true, (64449/200000)⟩, ⟨13, true, (7911/20000)⟩, ⟨25, true, (66119/200000)⟩, ⟨128, true, (758431/1000000)⟩, ⟨35, true, (712971/1000000)⟩, ⟨579, true, (84831/500000)⟩, ⟨247, false, (348911/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 116, [90, 15, 42], ⟨39, true, (435491/1000000)⟩⟩, ⟨.polynomial 67, [90, 89, 30], ⟨45, true, (315959/1000000)⟩⟩, ⟨.polynomial 117, [91, 14, 48], ⟨14, true, (458807/1000000)⟩⟩, ⟨.polynomial 118, [15, 48, 73], ⟨18, true, (51501/100000)⟩⟩, ⟨.polynomial 87, [89, 18, 81], ⟨123, true, (16357/40000)⟩⟩, ⟨.polynomial 68, [90, 37, 81], ⟨237, true, (147387/500000)⟩⟩, ⟨.polynomial 69, [91, 19, 48], ⟨239, true, (412711/1000000)⟩⟩, ⟨.polynomial 101, [90, 88, 29], ⟨248, true, (198269/500000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (198269/500000)⟩, ⟨239, true, (412711/1000000)⟩, ⟨237, true, (147387/500000)⟩, ⟨123, true, (16357/40000)⟩, ⟨18, true, (51501/100000)⟩, ⟨14, true, (458807/1000000)⟩, ⟨45, true, (315959/1000000)⟩, ⟨39, true, (435491/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 71, [52, 89, 29], ⟨258, true, (476007/1000000)⟩⟩, ⟨.polynomial 102, [63, 23, 90], ⟨168, false, (512577/1000000)⟩⟩, ⟨.polynomial 1, [64, 21, 80], ⟨278, false, (467969/1000000)⟩⟩, ⟨.polynomial 103, [0, 43, 92], ⟨678, false, (53239/200000)⟩⟩, ⟨.polynomial 119, [43, 53, 59], ⟨289, true, (736899/1000000)⟩⟩, ⟨.polynomial 72, [61, 30, 83], ⟨138, true, (114151/250000)⟩⟩, ⟨.polynomial 73, [60, 38, 24], ⟨146, true, (222571/500000)⟩⟩, ⟨.polynomial 104, [55, 41, 25], ⟨156, true, (413289/1000000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (413289/1000000)⟩, ⟨146, true, (222571/500000)⟩, ⟨138, true, (114151/250000)⟩, ⟨289, true, (736899/1000000)⟩, ⟨678, false, (53239/200000)⟩, ⟨278, false, (467969/1000000)⟩, ⟨168, false, (512577/1000000)⟩, ⟨258, true, (476007/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 89, [26, 86, 46], ⟨168, true, (397209/1000000)⟩⟩, ⟨.polynomial 120, [26, 98, 108, 49, 6], ⟨26, true, (18717/200000)⟩⟩, ⟨.polynomial 76, [29, 99, 22, 50, 7], ⟨126, true, (45891/200000)⟩⟩, ⟨.polynomial 106, [51, 6, 100, 60, 8], ⟨269, true, (107629/500000)⟩⟩, ⟨.polynomial 4, [25, 99, 20, 100, 88], ⟨358, true, (1239/10000)⟩⟩, ⟨.polynomial 6, [26, 98, 111, 99, 87], ⟨356, true, (87977/500000)⟩⟩, ⟨.polynomial 90, [112, 8, 22, 99, 88], ⟨368, true, (52711/500000)⟩⟩, ⟨.polynomial 8, [115, 72, 110, 27, 86], ⟨129, true, (4359/40000)⟩⟩]
def state47 : List Endpoint := [⟨129, true, (4359/40000)⟩, ⟨368, true, (52711/500000)⟩, ⟨356, true, (87977/500000)⟩, ⟨358, true, (1239/10000)⟩, ⟨269, true, (107629/500000)⟩, ⟨126, true, (45891/200000)⟩, ⟨26, true, (18717/200000)⟩, ⟨168, true, (397209/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 91, [19, 58, 0, 72, 44], ⟨139, true, (30931/200000)⟩⟩, ⟨.polynomial 10, [29, 96, 1, 97, 82], ⟨189, true, (124633/1000000)⟩⟩, ⟨.polynomial 107, [10, 96, 98, 36, 16], ⟨157, true, (9847/62500)⟩⟩, ⟨.polynomial 108, [110, 10, 108, 12, 50], ⟨468, true, (227369/1000000)⟩⟩, ⟨.polynomial 109, [29, 62, 40, 103, 46], ⟨79, true, (212077/1000000)⟩⟩, ⟨.polynomial 110, [23, 63, 40, 104, 48], ⟨137, true, (158843/1000000)⟩⟩, ⟨.polynomial 77, [24, 77, 61, 105, 49], ⟨378, true, (228363/1000000)⟩⟩, ⟨.polynomial 111, [63, 101, 62, 41, 51], ⟨678, true, (85743/500000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (85743/500000)⟩, ⟨378, true, (228363/1000000)⟩, ⟨137, true, (158843/1000000)⟩, ⟨79, true, (212077/1000000)⟩, ⟨468, true, (227369/1000000)⟩, ⟨157, true, (9847/62500)⟩, ⟨189, true, (124633/1000000)⟩, ⟨139, true, (30931/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 78, [63, 66, 73, 102, 52], ⟨789, true, (38851/250000)⟩⟩, ⟨.polynomial 112, [57, 103, 69, 43, 21], ⟨147, true, (33347/200000)⟩⟩, ⟨.polynomial 121, [58, 1, 70, 59, 22], ⟨479, true, (178299/1000000)⟩⟩, ⟨.polynomial 14, [27, 107, 39, 109, 91], ⟨148, true, (56983/250000)⟩⟩, ⟨.polynomial 15, [28, 79, 23, 110, 92], ⟨489, true, (169649/1000000)⟩⟩, ⟨.polynomial 113, [111, 46, 28, 126, 29, 125, 45], ⟨245, true, (120907/500000)⟩⟩, ⟨.polynomial 19, [2, 47, 42, 127, 30, 50, 97], ⟨78, true, (216397/1000000)⟩⟩, ⟨.polynomial 122, [113, 40, 18, 128, 118, 127, 47], ⟨345, true, (8011/62500)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (8011/62500)⟩, ⟨78, true, (216397/1000000)⟩, ⟨245, true, (120907/500000)⟩, ⟨489, true, (169649/1000000)⟩, ⟨148, true, (56983/250000)⟩, ⟨479, true, (178299/1000000)⟩, ⟨147, true, (33347/200000)⟩, ⟨789, true, (38851/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨345, true, (8011/62500)⟩, ⟨78, true, (216397/1000000)⟩, ⟨245, true, (120907/500000)⟩, ⟨489, true, (169649/1000000)⟩, ⟨148, true, (56983/250000)⟩, ⟨479, true, (178299/1000000)⟩, ⟨147, true, (33347/200000)⟩, ⟨789, true, (38851/250000)⟩, ⟨678, true, (85743/500000)⟩, ⟨378, true, (228363/1000000)⟩, ⟨137, true, (158843/1000000)⟩, ⟨79, true, (212077/1000000)⟩, ⟨468, true, (227369/1000000)⟩, ⟨157, true, (9847/62500)⟩, ⟨189, true, (124633/1000000)⟩, ⟨139, true, (30931/200000)⟩, ⟨129, true, (4359/40000)⟩, ⟨368, true, (52711/500000)⟩, ⟨356, true, (87977/500000)⟩, ⟨269, true, (107629/500000)⟩, ⟨126, true, (45891/200000)⟩, ⟨26, true, (18717/200000)⟩, ⟨138, true, (114151/250000)⟩, ⟨289, true, (736899/1000000)⟩, ⟨278, false, (467969/1000000)⟩, ⟨168, false, (512577/1000000)⟩, ⟨248, true, (198269/500000)⟩, ⟨239, true, (412711/1000000)⟩, ⟨237, true, (147387/500000)⟩, ⟨18, true, (51501/100000)⟩, ⟨14, true, (458807/1000000)⟩, ⟨45, true, (315959/1000000)⟩, ⟨39, true, (435491/1000000)⟩, ⟨37, true, (64449/200000)⟩, ⟨13, true, (7911/20000)⟩, ⟨25, true, (66119/200000)⟩, ⟨128, true, (758431/1000000)⟩, ⟨35, true, (712971/1000000)⟩, ⟨579, true, (84831/500000)⟩, ⟨247, false, (348911/1000000)⟩, ⟨27, true, (28919/200000)⟩, ⟨167, true, (142807/1000000)⟩, ⟨127, true, (267533/1000000)⟩, ⟨17, true, (217243/1000000)⟩, ⟨126, false, (344543/1000000)⟩, ⟨467, true, (153771/1000000)⟩, ⟨679, true, (111867/1000000)⟩, ⟨56, true, (18669/50000)⟩, ⟨457, true, (129959/1000000)⟩, ⟨278, true, (184561/500000)⟩, ⟨267, true, (54387/500000)⟩, ⟨169, true, (57487/500000)⟩, ⟨478, true, (105329/500000)⟩, ⟨235, true, (3983/10000)⟩, ⟨279, true, (55319/250000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (1749722927/2000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (1614193617/1953125000)⟩, ⟨28, false, (241349988407/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 63, 64, 65, 68, 69, 71, 72, 75, 76, 79, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [0, 21, 31, 87, 37, 85, 72], ⟨256, true, (16287/125000)⟩⟩, ⟨.polynomial 123, [31, 84, 5, 22, 30, 86, 45], ⟨48, true, (162383/500000)⟩⟩, ⟨.polynomial 80, [33, 51, 80, 42, 0, 86, 70], ⟨247, true, (183203/1000000)⟩⟩, ⟨.polynomial 94, [81, 57, 6, 87, 80, 52, 42], ⟨589, true, (40517/200000)⟩⟩, ⟨.polynomial 82, [85, 27, 55, 90, 19, 87, 62], ⟨369, true, (112983/1000000)⟩⟩, ⟨.polynomial 124, [2, 22, 57, 92, 31, 85, 29], ⟨346, true, (161939/1000000)⟩⟩, ⟨.polynomial 31, [41, 85, 90, 38, 96, 33, 62], ⟨27, true, (145709/1000000)⟩⟩, ⟨.polynomial 95, [11, 91, 43, 55, 33, 20, 70], ⟨578, true, (103977/500000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (103977/500000)⟩, ⟨27, true, (145709/1000000)⟩, ⟨346, true, (161939/1000000)⟩, ⟨369, true, (112983/1000000)⟩, ⟨589, true, (40517/200000)⟩, ⟨247, true, (183203/1000000)⟩, ⟨48, true, (162383/500000)⟩, ⟨256, true, (16287/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 34, [61, 82, 92, 30, 36, 84, 66], ⟨357, true, (50351/250000)⟩⟩, ⟨.polynomial 114, [59, 23, 55, 45, 28, 83, 34], ⟨279, true, (231027/1000000)⟩⟩, ⟨.polynomial 39, [3, 100, 94], ⟨25, true, (331709/1000000)⟩⟩, ⟨.polynomial 125, [32, 99, 94], ⟨28, true, (55917/200000)⟩⟩, ⟨.polynomial 45, [55, 13, 86], ⟨18, true, (6583/12500)⟩⟩, ⟨.polynomial 46, [100, 12, 31], ⟨235, true, (1597/4000)⟩⟩, ⟨.polynomial 48, [99, 97, 26], ⟨248, true, (413369/1000000)⟩⟩, ⟨.polynomial 126, [65, 98, 23], ⟨278, true, (18663/50000)⟩⟩]
def state51 : List Endpoint := [⟨278, true, (18663/50000)⟩, ⟨248, true, (413369/1000000)⟩, ⟨235, true, (1597/4000)⟩, ⟨18, true, (6583/12500)⟩, ⟨28, true, (55917/200000)⟩, ⟨25, true, (331709/1000000)⟩, ⟨279, true, (231027/1000000)⟩, ⟨357, true, (50351/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 85, [0, 6, 23], ⟨289, true, (759691/1000000)⟩⟩, ⟨.polynomial 85, [1, 7, 74], ⟨789, false, (272183/1000000)⟩⟩, ⟨.polynomial 55, [28, 27, 92], ⟨138, true, (240103/500000)⟩⟩, ⟨.polynomial 127, [64, 24, 65], ⟨469, true, (443937/1000000)⟩⟩, ⟨.polynomial 56, [61, 94, 28], ⟨168, true, (407293/1000000)⟩⟩, ⟨.polynomial 100, [6, 45], ⟨478, true, (112137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [95, 105, 110, 43, 53, 24, 100], ⟨456, true, (41157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 41, 70, 115, 112, 38, 98], ⟨169, true, (59641/500000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (59641/500000)⟩, ⟨456, true, (41157/250000)⟩, ⟨478, true, (112137/500000)⟩, ⟨168, true, (407293/1000000)⟩, ⟨469, true, (443937/1000000)⟩, ⟨138, true, (240103/500000)⟩, ⟨789, false, (272183/1000000)⟩, ⟨289, true, (759691/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨169, true, (59641/500000)⟩, ⟨456, true, (41157/250000)⟩, ⟨478, true, (112137/500000)⟩, ⟨168, true, (407293/1000000)⟩, ⟨469, true, (443937/1000000)⟩, ⟨138, true, (240103/500000)⟩, ⟨789, false, (272183/1000000)⟩, ⟨289, true, (759691/1000000)⟩, ⟨248, true, (413369/1000000)⟩, ⟨235, true, (1597/4000)⟩, ⟨18, true, (6583/12500)⟩, ⟨28, true, (55917/200000)⟩, ⟨25, true, (331709/1000000)⟩, ⟨279, true, (231027/1000000)⟩, ⟨357, true, (50351/250000)⟩, ⟨578, true, (103977/500000)⟩, ⟨27, true, (145709/1000000)⟩, ⟨346, true, (161939/1000000)⟩, ⟨369, true, (112983/1000000)⟩, ⟨589, true, (40517/200000)⟩, ⟨78, true, (216397/1000000)⟩, ⟨148, true, (56983/250000)⟩, ⟨147, true, (33347/200000)⟩, ⟨789, true, (38851/250000)⟩, ⟨678, true, (85743/500000)⟩, ⟨137, true, (158843/1000000)⟩, ⟨79, true, (212077/1000000)⟩, ⟨468, true, (227369/1000000)⟩, ⟨189, true, (124633/1000000)⟩, ⟨139, true, (30931/200000)⟩, ⟨129, true, (4359/40000)⟩, ⟨126, true, (45891/200000)⟩, ⟨26, true, (18717/200000)⟩, ⟨278, false, (467969/1000000)⟩, ⟨45, true, (315959/1000000)⟩, ⟨37, true, (64449/200000)⟩, ⟨13, true, (7911/20000)⟩, ⟨128, true, (758431/1000000)⟩, ⟨35, true, (712971/1000000)⟩, ⟨579, true, (84831/500000)⟩, ⟨127, true, (267533/1000000)⟩, ⟨17, true, (217243/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨248, false, (65682924741/100000000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (876040763/1000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 28, 30, 31, 32, 34, 35, 36, 38, 39, 40, 44, 45, 48, 55, 57, 58, 60, 61, 62, 66, 67, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 14, 73, 35, 72, 29, 58], ⟨179, true, (49773/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 23, 42, 75, 33, 69, 32], ⟨267, true, (109987/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [56, 24, 43, 76, 13, 10, 39], ⟨278, true, (94337/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [55, 26, 29, 23, 37, 64, 63], ⟨457, true, (132551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 21, 72, 74, 16, 42, 38], ⟨56, true, (23491/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 69, 36, 75, 18, 67, 4], ⟨679, true, (11339/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [54, 33, 72, 74, 73, 2, 21], ⟨567, true, (28719/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [52, 46, 20, 74, 75, 8, 11], ⟨467, true, (158373/1000000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (158373/1000000)⟩, ⟨567, true, (28719/250000)⟩, ⟨679, true, (11339/100000)⟩, ⟨56, true, (23491/62500)⟩, ⟨457, true, (132551/1000000)⟩, ⟨278, true, (94337/250000)⟩, ⟨267, true, (109987/1000000)⟩, ⟨179, true, (49773/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 2,1, false⟩, [52, 11, 74, 39, 52], ⟨126, false, (328209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [53, 12, 75, 40, 17, 30], ⟨468, true, (114399/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [54, 67, 7, 50, 54], ⟨127, false, (179077/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [55, 68, 8, 51, 41, 54], ⟨279, false, (329257/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [56, 69, 9, 52, 81, 17], ⟨378, true, (229153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 1,8, false⟩, [57, 70, 10, 53, 57], ⟨178, false, (183621/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,2, false⟩, [47, 38, 80, 12, 30, 25], ⟨26, true, (94667/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [48, 39, 81, 13, 55, 52], ⟨126, true, (231421/1000000)⟩⟩]
def state54 : List Endpoint := [⟨126, true, (231421/1000000)⟩, ⟨26, true, (94667/1000000)⟩, ⟨178, false, (183621/1000000)⟩, ⟨378, true, (229153/1000000)⟩, ⟨279, false, (329257/1000000)⟩, ⟨127, false, (179077/500000)⟩, ⟨468, true, (114399/500000)⟩, ⟨126, false, (328209/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,9, true⟩, [49, 40, 82, 14, 29, 23], ⟨269, true, (112231/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,7, false⟩, [50, 41, 83, 15, 6, 74], ⟨167, false, (180943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,8, false⟩, [51, 42, 84, 16, 62, 4], ⟨168, false, (505621/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, true⟩, [52, 43, 85, 17, 62, 25], ⟨689, false, (550383/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [62, 43, 82, 7, 56, 30, 92], ⟨17, true, (227289/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [63, 44, 83, 8, 85, 24, 21], ⟨167, true, (147197/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 0,2, false⟩, [3, 46, 79, 0, 98, 7, 33], ⟨27, true, (1181/8000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,4, true⟩, [4, 47, 80, 1, 72, 91, 31], ⟨247, false, (64517/200000)⟩⟩]
def state55 : List Endpoint := [⟨247, false, (64517/200000)⟩, ⟨27, true, (1181/8000)⟩, ⟨167, true, (147197/1000000)⟩, ⟨17, true, (227289/1000000)⟩, ⟨689, false, (550383/1000000)⟩, ⟨168, false, (505621/1000000)⟩, ⟨167, false, (180943/1000000)⟩, ⟨269, true, (112231/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨247, false, (64517/200000)⟩, ⟨27, true, (1181/8000)⟩, ⟨167, true, (147197/1000000)⟩, ⟨17, true, (227289/1000000)⟩, ⟨689, false, (550383/1000000)⟩, ⟨167, false, (180943/1000000)⟩, ⟨269, true, (112231/500000)⟩, ⟨126, true, (231421/1000000)⟩, ⟨26, true, (94667/1000000)⟩, ⟨279, false, (329257/1000000)⟩, ⟨127, false, (179077/500000)⟩, ⟨468, true, (114399/500000)⟩, ⟨126, false, (328209/1000000)⟩, ⟨467, true, (158373/1000000)⟩, ⟨567, true, (28719/250000)⟩, ⟨679, true, (11339/100000)⟩, ⟨56, true, (23491/62500)⟩, ⟨278, true, (94337/250000)⟩, ⟨267, true, (109987/1000000)⟩, ⟨179, true, (49773/500000)⟩, ⟨169, true, (59641/500000)⟩, ⟨478, true, (112137/500000)⟩, ⟨235, true, (1597/4000)⟩, ⟨279, true, (231027/1000000)⟩, ⟨369, true, (112983/1000000)⟩, ⟨589, true, (40517/200000)⟩, ⟨78, true, (216397/1000000)⟩, ⟨147, true, (33347/200000)⟩, ⟨789, true, (38851/250000)⟩, ⟨678, true, (85743/500000)⟩, ⟨137, true, (158843/1000000)⟩, ⟨189, true, (124633/1000000)⟩, ⟨129, true, (4359/40000)⟩, ⟨128, true, (758431/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨258, false, (165005547169/200000000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨14, false, (376399/500000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (296356781441/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267280114099/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 33, 37, 42, 43, 44, 46, 47, 48, 49, 52, 54, 61, 66, 67, 68, 70, 71, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [4, 28, 15, 29, 7, 33, 32], ⟨127, true, (277349/1000000)⟩⟩, ⟨.polynomial 61, [51, 15], ⟨35, true, (357363/500000)⟩⟩, ⟨.polynomial 62, [20, 4], ⟨128, true, (382017/500000)⟩⟩, ⟨.polynomial 128, [11, 61, 56], ⟨28, true, (280667/1000000)⟩⟩, ⟨.polynomial 118, [7, 30, 48], ⟨18, true, (268343/500000)⟩⟩, ⟨.polynomial 87, [62, 12, 56], ⟨123, true, (417421/1000000)⟩⟩, ⟨.polynomial 68, [63, 24, 56], ⟨237, true, (295987/1000000)⟩⟩, ⟨.polynomial 69, [64, 13, 31], ⟨239, true, (86089/200000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (86089/200000)⟩, ⟨237, true, (295987/1000000)⟩, ⟨123, true, (417421/1000000)⟩, ⟨18, true, (268343/500000)⟩, ⟨28, true, (280667/1000000)⟩, ⟨128, true, (382017/500000)⟩, ⟨35, true, (357363/500000)⟩, ⟨127, true, (277349/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 101, [63, 61, 19], ⟨248, true, (207399/500000)⟩⟩, ⟨.polynomial 102, [45, 16, 62], ⟨168, false, (504081/1000000)⟩⟩, ⟨.polynomial 1, [46, 9, 54], ⟨278, false, (458153/1000000)⟩⟩, ⟨.polynomial 103, [0, 29, 64], ⟨678, false, (127583/500000)⟩⟩, ⟨.polynomial 119, [29, 35, 40], ⟨289, true, (763779/1000000)⟩⟩, ⟨.polynomial 73, [40, 26, 15], ⟨146, true, (94461/200000)⟩⟩, ⟨.polynomial 89, [16, 58, 43], ⟨168, true, (411683/1000000)⟩⟩, ⟨.polynomial 129, [44, 30, 43], ⟨689, true, (11007/25000)⟩⟩]
def state57 : List Endpoint := [⟨689, true, (11007/25000)⟩, ⟨168, true, (411683/1000000)⟩, ⟨146, true, (94461/200000)⟩, ⟨289, true, (763779/1000000)⟩, ⟨678, false, (127583/500000)⟩, ⟨278, false, (458153/1000000)⟩, ⟨168, false, (504081/1000000)⟩, ⟨248, true, (207399/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 120, [17, 69, 12, 34, 5], ⟨26, true, (1521/15625)⟩⟩, ⟨.polynomial 76, [16, 70, 14, 35, 6], ⟨126, true, (239717/1000000)⟩⟩, ⟨.polynomial 6, [16, 69, 80, 70, 60], ⟨356, true, (176201/1000000)⟩⟩, ⟨.polynomial 8, [82, 50, 78, 16, 59], ⟨129, true, (21957/200000)⟩⟩, ⟨.polynomial 91, [14, 39, 0, 50, 30], ⟨139, true, (41177/250000)⟩⟩, ⟨.polynomial 10, [18, 66, 1, 67, 59], ⟨189, true, (25111/200000)⟩⟩, ⟨.polynomial 108, [77, 7, 75, 8, 34], ⟨468, true, (250483/1000000)⟩⟩, ⟨.polynomial 130, [41, 7, 76, 38, 11], ⟨269, true, (46221/200000)⟩⟩]
def state58 : List Endpoint := [⟨269, true, (46221/200000)⟩, ⟨468, true, (250483/1000000)⟩, ⟨189, true, (25111/200000)⟩, ⟨139, true, (41177/250000)⟩, ⟨129, true, (21957/200000)⟩, ⟨356, true, (176201/1000000)⟩, ⟨126, true, (239717/1000000)⟩, ⟨26, true, (1521/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 110, [17, 43, 23, 73, 33], ⟨137, true, (6713/40000)⟩⟩, ⟨.polynomial 77, [18, 53, 42, 74, 34], ⟨378, true, (61571/250000)⟩⟩, ⟨.polynomial 131, [25, 41, 44, 45, 31], ⟨279, true, (234313/1000000)⟩⟩, ⟨.polynomial 78, [44, 46, 0, 71, 37], ⟨789, true, (165723/1000000)⟩⟩, ⟨.polynomial 79, [46, 0, 45, 43, 16], ⟨279, true, (119559/500000)⟩⟩, ⟨.polynomial 79, [47, 1, 46, 44, 38], ⟨678, true, (18531/100000)⟩⟩, ⟨.polynomial 112, [43, 74, 51, 32, 18], ⟨147, true, (93549/500000)⟩⟩, ⟨.polynomial 15, [22, 56, 18, 79, 68], ⟨489, true, (187949/1000000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (187949/1000000)⟩, ⟨147, true, (93549/500000)⟩, ⟨678, true, (18531/100000)⟩, ⟨279, true, (119559/500000)⟩, ⟨789, true, (165723/1000000)⟩, ⟨279, true, (234313/1000000)⟩, ⟨378, true, (61571/250000)⟩, ⟨137, true, (6713/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨489, true, (187949/1000000)⟩, ⟨147, true, (93549/500000)⟩, ⟨678, true, (18531/100000)⟩, ⟨279, true, (119559/500000)⟩, ⟨789, true, (165723/1000000)⟩, ⟨378, true, (61571/250000)⟩, ⟨137, true, (6713/40000)⟩, ⟨269, true, (46221/200000)⟩, ⟨468, true, (250483/1000000)⟩, ⟨189, true, (25111/200000)⟩, ⟨139, true, (41177/250000)⟩, ⟨129, true, (21957/200000)⟩, ⟨356, true, (176201/1000000)⟩, ⟨126, true, (239717/1000000)⟩, ⟨26, true, (1521/15625)⟩, ⟨168, false, (504081/1000000)⟩, ⟨239, true, (86089/200000)⟩, ⟨237, true, (295987/1000000)⟩, ⟨18, true, (268343/500000)⟩, ⟨28, true, (280667/1000000)⟩, ⟨128, true, (382017/500000)⟩, ⟨247, false, (64517/200000)⟩, ⟨167, true, (147197/1000000)⟩, ⟨17, true, (227289/1000000)⟩, ⟨689, false, (550383/1000000)⟩, ⟨127, false, (179077/500000)⟩, ⟨679, true, (11339/100000)⟩, ⟨56, true, (23491/62500)⟩, ⟨278, true, (94337/250000)⟩, ⟨267, true, (109987/1000000)⟩, ⟨169, true, (59641/500000)⟩, ⟨235, true, (1597/4000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨35, false, (13686/15625)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 24, 25, 27, 28, 29, 32, 34, 35, 36, 42, 47, 48, 49, 50, 52, 54, 66, 67, 68, 71, 73, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 94, [41, 3, 0, 46, 40, 28, 21], ⟨589, true, (231909/1000000)⟩⟩, ⟨.polynomial 32, [39, 17, 29, 11, 21, 43, 26], ⟨389, true, (483699/1000000)⟩⟩, ⟨.polynomial 114, [31, 11, 28, 22, 9, 40, 17], ⟨279, true, (241897/1000000)⟩⟩, ⟨.polynomial 132, [58, 5, 21, 32, 22, 25, 37], ⟨67, true, (141913/1000000)⟩⟩, ⟨.polynomial 133, [42, 11, 32, 34, 24, 30, 28], ⟨127, true, (278237/1000000)⟩⟩, ⟨.polynomial 134, [36, 9, 51, 3, 22, 4, 38], ⟨357, true, (20513/100000)⟩⟩, ⟨.polynomial 125, [20, 56, 51], ⟨28, true, (17709/62500)⟩⟩, ⟨.polynomial 135, [61, 3, 50], ⟨37, true, (327913/1000000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (327913/1000000)⟩, ⟨28, true, (17709/62500)⟩, ⟨357, true, (20513/100000)⟩, ⟨127, true, (278237/1000000)⟩, ⟨67, true, (141913/1000000)⟩, ⟨279, true, (241897/1000000)⟩, ⟨389, true, (483699/1000000)⟩, ⟨589, true, (231909/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 48, [55, 53, 16], ⟨248, true, (436483/1000000)⟩⟩, ⟨.polynomial 53, [4, 43, 47], ⟨278, false, (91453/200000)⟩⟩, ⟨.polynomial 126, [39, 55, 12], ⟨278, true, (388297/1000000)⟩⟩, ⟨.polynomial 85, [0, 8, 44], ⟨789, false, (61569/250000)⟩⟩, ⟨.polynomial 55, [18, 17, 50], ⟨138, true, (507109/1000000)⟩⟩, ⟨.polynomial 56, [35, 51, 15], ⟨168, true, (425507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 26, 41, 68, 65, 24, 53], ⟨169, true, (12377/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 9, 67, 7, 66, 25, 54], ⟨179, true, (100613/1000000)⟩⟩]
def state61 : List Endpoint := [⟨179, true, (100613/1000000)⟩, ⟨169, true, (12377/100000)⟩, ⟨168, true, (425507/1000000)⟩, ⟨138, true, (507109/1000000)⟩, ⟨789, false, (61569/250000)⟩, ⟨278, true, (388297/1000000)⟩, ⟨278, false, (91453/200000)⟩, ⟨248, true, (436483/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨179, true, (100613/1000000)⟩, ⟨169, true, (12377/100000)⟩, ⟨168, true, (425507/1000000)⟩, ⟨138, true, (507109/1000000)⟩, ⟨789, false, (61569/250000)⟩, ⟨278, false, (91453/200000)⟩, ⟨248, true, (436483/1000000)⟩, ⟨28, true, (17709/62500)⟩, ⟨127, true, (278237/1000000)⟩, ⟨279, true, (241897/1000000)⟩, ⟨147, true, (93549/500000)⟩, ⟨678, true, (18531/100000)⟩, ⟨789, true, (165723/1000000)⟩, ⟨129, true, (21957/200000)⟩, ⟨126, true, (239717/1000000)⟩, ⟨26, true, (1521/15625)⟩, ⟨128, true, (382017/500000)⟩, ⟨17, true, (227289/1000000)⟩, ⟨389, false, (325215751543/500000000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨128, false, (82850184839/100000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨14, false, (376399/500000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 17, 18, 20, 27, 29, 30, 36, 39, 48, 49, 50, 51, 52, 54, 58, 60, 61, 63, 64, 65, 69] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [22, 10, 17, 30, 15, 27, 14], ⟨267, true, (28051/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [23, 11, 18, 31, 8, 7, 17], ⟨278, true, (97241/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [23, 27, 16, 31, 11, 26, 2], ⟨679, true, (57537/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,1, false⟩, [23, 26, 1, 11, 23], ⟨127, false, (173269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 2,9, false⟩, [24, 27, 2, 12, 17, 23], ⟨279, false, (15753/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,8, false⟩, [25, 28, 3, 13, 33, 8], ⟨378, true, (62129/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,1, true⟩, [11, 17, 32, 5, 14, 22], ⟨126, true, (244067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,7, false⟩, [12, 18, 33, 6, 3, 30], ⟨167, false, (42051/250000)⟩⟩]
def state62 : List Endpoint := [⟨167, false, (42051/250000)⟩, ⟨126, true, (244067/1000000)⟩, ⟨378, true, (62129/250000)⟩, ⟨279, false, (15753/50000)⟩, ⟨127, false, (173269/500000)⟩, ⟨679, true, (57537/500000)⟩, ⟨278, true, (97241/250000)⟩, ⟨267, true, (28051/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 8,9, true⟩, [13, 19, 34, 7, 27, 12], ⟨689, false, (533231/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,6, false⟩, [27, 21, 33, 3, 34, 11, 10], ⟨167, true, (152299/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,1, true⟩, [1, 22, 7, 21, 3, 26, 23], ⟨127, true, (73177/250000)⟩⟩, ⟨.polynomial 1, [31, 0, 34], ⟨278, false, (221397/500000)⟩⟩, ⟨.polynomial 103, [11, 38, 23], ⟨278, true, (195257/500000)⟩⟩, ⟨.polynomial 103, [1, 12, 39], ⟨678, false, (23759/100000)⟩⟩, ⟨.polynomial 111, [13, 37, 1, 4, 0], ⟨127, true, (58849/200000)⟩⟩, ⟨.polynomial 131, [0, 12, 14, 15, 7], ⟨279, true, (134209/500000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (134209/500000)⟩, ⟨127, true, (58849/200000)⟩, ⟨678, false, (23759/100000)⟩, ⟨278, true, (195257/500000)⟩, ⟨278, false, (221397/500000)⟩, ⟨127, true, (73177/250000)⟩, ⟨167, true, (152299/1000000)⟩, ⟨689, false, (533231/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨279, true, (134209/500000)⟩, ⟨678, false, (23759/100000)⟩, ⟨278, true, (195257/500000)⟩, ⟨167, false, (42051/250000)⟩, ⟨279, false, (15753/50000)⟩, ⟨127, false, (173269/500000)⟩, ⟨679, true, (57537/500000)⟩, ⟨267, true, (28051/250000)⟩, ⟨179, true, (100613/1000000)⟩, ⟨289, false, (87647/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 2, 3, 8, 11, 12, 13, 15, 16, 35, 39, 42] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 78, [2, 8, 0, 10, 5], ⟨789, true, (37083/200000)⟩⟩, ⟨.polynomial 79, [8, 0, 3, 7, 2], ⟨279, true, (8647/31250)⟩⟩, ⟨.polynomial 79, [9, 1, 4, 8, 6], ⟨678, true, (104333/500000)⟩⟩, ⟨.polynomial 136, [13, 9, 11, 0, 6], ⟨789, true, (4711/25000)⟩⟩, ⟨.polynomial 126, [11, 15, 1], ⟨278, true, (41387/100000)⟩⟩, ⟨.polynomial 85, [3, 14, 1], ⟨278, false, (205663/500000)⟩⟩]
def state64 : List Endpoint := [⟨278, false, (205663/500000)⟩, ⟨278, true, (41387/100000)⟩, ⟨789, true, (4711/25000)⟩, ⟨678, true, (104333/500000)⟩, ⟨279, true, (8647/31250)⟩, ⟨789, true, (37083/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact false_of_endpoints (index := areaIndex (2,7,8))
    (l := 1) (u := 0) (low := (41387/100000)) (high := (205663/500000))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpmmpmppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmppmpmpp
