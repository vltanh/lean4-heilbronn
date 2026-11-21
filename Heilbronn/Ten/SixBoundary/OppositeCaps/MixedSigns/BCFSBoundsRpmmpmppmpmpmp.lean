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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppmpmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpmp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2497617441/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-36513820021/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((13015873959/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-391721417/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2496385197/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-36493/250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-131382143277/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((373310583/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (2573012591/3125000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨139, false, (679204942791/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨237, false, (73664562153/125000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨235, false, (376187/500000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨18, false, (376399/500000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (302691686263/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (140890048669/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35357079581/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2573012591/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2573012591/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (14989828153/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((14989828153/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (32257576579/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((32257576579/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (679204942791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((679204942791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2567535943/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2567535943/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (82702813549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((82702813549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51563029879/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51563029879/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (825056649817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825056649817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (87647/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((87647/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (820989449/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((820989449/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17526757053/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17526757053/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (73664562153/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((73664562153/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329689910613/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329689910613/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (376187/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((376187/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (2574247641/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((2574247641/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87603545121/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87603545121/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (376399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((376399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (874838624343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874838624343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (41308597453/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((41308597453/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (830049141409/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((830049141409/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (19082572793/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((19082572793/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13686/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13686/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12913488827/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12913488827/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (9548049991/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((9548049991/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (660955148351/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((660955148351/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (302691686263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-302691686263/1000000000000))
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
    floor_seed hs (4,5,1) true (24772689701/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-24772689701/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133643495249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133643495249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (530199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-530199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (1939/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1939/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (140890048669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-140890048669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (530199/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-530199/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2736671637/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 2 4 5 false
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
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (35357079581/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 3 4 false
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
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
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 75, 70], ⟨357, false, (15747/31250)⟩⟩, ⟨.polynomial 1, [83, 60, 81, 62, 8], ⟨24, true, (210237/1000000)⟩⟩, ⟨.polynomial 2, [84, 56, 82, 58, 9], ⟨29, true, (54707/500000)⟩⟩, ⟨.polynomial 3, [63, 57, 61, 58, 15], ⟨269, true, (138167/1000000)⟩⟩, ⟨.polynomial 4, [82, 55, 78, 57, 30], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 5, [84, 54, 81, 57, 29], ⟨346, true, (15581/125000)⟩⟩, ⟨.polynomial 6, [83, 57, 80, 58, 32], ⟨138, true, (210381/1000000)⟩⟩, ⟨.polynomial 7, [85, 56, 83, 57, 31], ⟨356, true, (1083/6250)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (1083/6250)⟩, ⟨138, true, (210381/1000000)⟩, ⟨346, true, (15581/125000)⟩, ⟨358, true, (59993/500000)⟩, ⟨269, true, (138167/1000000)⟩, ⟨29, true, (54707/500000)⟩, ⟨24, true, (210237/1000000)⟩, ⟨357, false, (15747/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 65, 78, 75, 36], ⟨357, true, (68453/500000)⟩⟩, ⟨.polynomial 9, [86, 44, 78, 59, 12], ⟨15, true, (55699/500000)⟩⟩, ⟨.polynomial 10, [87, 40, 79, 3, 29], ⟨139, true, (8087/62500)⟩⟩, ⟨.polynomial 11, [86, 68, 81, 76, 10], ⟨27, true, (102983/1000000)⟩⟩, ⟨.polynomial 12, [71, 45, 66, 55, 21], ⟨489, true, (54841/500000)⟩⟩, ⟨.polynomial 13, [10, 43, 82, 67, 31], ⟨129, true, (108521/1000000)⟩⟩, ⟨.polynomial 14, [77, 43, 68, 61, 16], ⟨279, true, (7013/50000)⟩⟩, ⟨.polynomial 15, [77, 89, 58, 99, 74, 93, 41], ⟨258, true, (151937/500000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (151937/500000)⟩, ⟨279, true, (7013/50000)⟩, ⟨129, true, (108521/1000000)⟩, ⟨489, true, (54841/500000)⟩, ⟨27, true, (102983/1000000)⟩, ⟨139, true, (8087/62500)⟩, ⟨15, true, (55699/500000)⟩, ⟨357, true, (68453/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 92, 57, 100, 76, 93, 42], ⟨126, true, (30613/250000)⟩⟩, ⟨.polynomial 17, [47, 101, 71, 94, 3, 91, 24], ⟨39, true, (151053/500000)⟩⟩, ⟨.polynomial 18, [95, 78, 67, 16, 94, 79, 35], ⟨16, true, (17983/125000)⟩⟩, ⟨.polynomial 19, [48, 86, 65, 76, 66, 3, 27], ⟨378, true, (21307/200000)⟩⟩, ⟨.polynomial 20, [73, 101, 93, 86, 98, 80, 46], ⟨256, true, (123453/1000000)⟩⟩, ⟨.polynomial 21, [100, 78, 74, 9, 94, 86, 46], ⟨247, true, (141/1000)⟩⟩, ⟨.polynomial 22, [20, 14, 82, 100, 103, 75, 38], ⟨46, true, (149543/1000000)⟩⟩, ⟨.polynomial 23, [83, 16, 78, 75, 82, 72, 38], ⟨468, true, (143803/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (143803/1000000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨247, true, (141/1000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨378, true, (21307/200000)⟩, ⟨16, true, (17983/125000)⟩, ⟨39, true, (151053/500000)⟩, ⟨126, true, (30613/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 90, 78, 73, 10, 72, 31], ⟨369, true, (121617/1000000)⟩⟩, ⟨.polynomial 25, [108, 72, 82, 7, 95, 88, 29], ⟨27, true, (26579/250000)⟩⟩, ⟨.polynomial 26, [85, 60, 13, 83, 80, 70, 37], ⟨578, true, (359/3125)⟩⟩, ⟨.polynomial 27, [80, 95, 100, 75, 105, 3, 53], ⟨568, true, (83057/500000)⟩⟩, ⟨.polynomial 28, [106, 59, 18, 75, 105, 62, 33], ⟨79, true, (115137/1000000)⟩⟩, ⟨.polynomial 29, [3, 99, 86], ⟨25, true, (73079/250000)⟩⟩, ⟨.polynomial 30, [106, 7, 24], ⟨34, true, (367191/1000000)⟩⟩, ⟨.polynomial 31, [107, 12, 80], ⟨13, true, (41233/125000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (41233/125000)⟩, ⟨34, true, (367191/1000000)⟩, ⟨25, true, (73079/250000)⟩, ⟨79, true, (115137/1000000)⟩, ⟨568, true, (83057/500000)⟩, ⟨578, true, (359/3125)⟩, ⟨27, true, (26579/250000)⟩, ⟨369, true, (121617/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [98, 92, 26], ⟨234, true, (38831/125000)⟩⟩, ⟨.polynomial 33, [99, 12, 25], ⟨235, true, (389733/1000000)⟩⟩, ⟨.polynomial 34, [100, 17, 83], ⟨123, true, (77113/250000)⟩⟩, ⟨.polynomial 35, [101, 31, 10], ⟨239, true, (22049/62500)⟩⟩, ⟨.polynomial 36, [96, 91, 12], ⟨248, true, (329803/1000000)⟩⟩, ⟨.polynomial 37, [15, 22, 75], ⟨249, true, (18713/50000)⟩⟩, ⟨.polynomial 38, [17, 93, 10], ⟨258, true, (382567/1000000)⟩⟩, ⟨.polynomial 39, [96, 24, 73], ⟨259, true, (16313/50000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (16313/50000)⟩, ⟨258, true, (382567/1000000)⟩, ⟨249, true, (18713/50000)⟩, ⟨248, true, (329803/1000000)⟩, ⟨239, true, (22049/62500)⟩, ⟨123, true, (77113/250000)⟩, ⟨235, true, (389733/1000000)⟩, ⟨234, true, (38831/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [31, 87, 74], ⟨359, true, (161453/500000)⟩⟩, ⟨.polynomial 41, [21, 88, 70], ⟨389, true, (58507/200000)⟩⟩, ⟨.polynomial 42, [2, 70], ⟨59, true, (23093/200000)⟩⟩, ⟨.polynomial 43, [118, 66], ⟨78, true, (148891/1000000)⟩⟩, ⟨.polynomial 44, [9, 58], ⟨127, true, (65381/500000)⟩⟩, ⟨.polynomial 45, [4, 47], ⟨589, true, (59633/500000)⟩⟩, ⟨.polynomial 46, [13], ⟨123, true, (38831/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 104, 117, 21, 125, 13], ⟨357, true, (152487/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (152487/1000000)⟩, ⟨123, true, (38831/125000)⟩, ⟨589, true, (59633/500000)⟩, ⟨127, true, (65381/500000)⟩, ⟨78, true, (148891/1000000)⟩, ⟨59, true, (23093/200000)⟩, ⟨389, true, (58507/200000)⟩, ⟨359, true, (161453/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨357, true, (152487/1000000)⟩, ⟨123, true, (38831/125000)⟩, ⟨589, true, (59633/500000)⟩, ⟨127, true, (65381/500000)⟩, ⟨78, true, (148891/1000000)⟩, ⟨59, true, (23093/200000)⟩, ⟨389, true, (58507/200000)⟩, ⟨259, true, (16313/50000)⟩, ⟨258, true, (382567/1000000)⟩, ⟨249, true, (18713/50000)⟩, ⟨248, true, (329803/1000000)⟩, ⟨239, true, (22049/62500)⟩, ⟨235, true, (389733/1000000)⟩, ⟨234, true, (38831/125000)⟩, ⟨13, true, (41233/125000)⟩, ⟨34, true, (367191/1000000)⟩, ⟨25, true, (73079/250000)⟩, ⟨79, true, (115137/1000000)⟩, ⟨578, true, (359/3125)⟩, ⟨369, true, (121617/1000000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨247, true, (141/1000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨16, true, (17983/125000)⟩, ⟨126, true, (30613/250000)⟩, ⟨279, true, (7013/50000)⟩, ⟨129, true, (108521/1000000)⟩, ⟨139, true, (8087/62500)⟩, ⟨356, true, (1083/6250)⟩, ⟨358, true, (59993/500000)⟩, ⟨269, true, (138167/1000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (302691686263/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 29, 31, 33, 34, 37, 40, 43, 44, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 83, 84, 85, 86, 87, 88, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 108, 109, 112, 114, 116, 117, 118, 119, 120, 121, 122, 124, 126, 128, 129, 130, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [50, 69, 23, 88, 15, 72], ⟨346, true, (126569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [51, 70, 24, 89, 87, 74, 67], ⟨456, true, (72897/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 70, 83, 90, 87, 74, 64], ⟨146, true, (327969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [52, 71, 84, 91, 85, 30, 59], ⟨169, true, (136353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [51, 65, 21, 88, 95, 81, 34], ⟨267, true, (24521/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [52, 66, 22, 89, 92, 76, 11], ⟨378, true, (68199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 24, 10, 89, 88, 64, 62], ⟨179, true, (28193/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [52, 62, 24, 11, 93, 72, 71], ⟨457, true, (22549/200000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (22549/200000)⟩, ⟨179, true, (28193/250000)⟩, ⟨378, true, (68199/500000)⟩, ⟨267, true, (24521/250000)⟩, ⟨169, true, (136353/1000000)⟩, ⟨146, true, (327969/1000000)⟩, ⟨456, true, (72897/500000)⟩, ⟨346, true, (126569/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [52, 7, 85, 88, 24, 97, 94], ⟨56, true, (170061/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [53, 8, 86, 89, 101, 23, 94], ⟨16, true, (6107/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 9, 87, 90, 86, 10, 2], ⟨567, true, (104181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [54, 80, 35, 91, 21, 82, 73], ⟨468, true, (19079/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [55, 81, 36, 92, 20, 41, 71], ⟨568, true, (182789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 82, 37, 93, 38, 80, 6], ⟨679, true, (51227/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 77, 17, 35, 21, 78, 72], ⟨579, true, (58877/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [56, 3, 90, 92, 24, 89], ⟨269, true, (75631/500000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (75631/500000)⟩, ⟨579, true, (58877/500000)⟩, ⟨679, true, (51227/500000)⟩, ⟨568, true, (182789/1000000)⟩, ⟨468, true, (19079/125000)⟩, ⟨567, true, (104181/1000000)⟩, ⟨16, true, (6107/40000)⟩, ⟨56, true, (170061/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [57, 4, 91, 93, 58, 48], ⟨146, false, (73429/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 77, 20, 93, 30, 90, 89], ⟨347, true, (190899/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 78, 21, 94, 95, 16, 15], ⟨467, true, (31963/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [58, 79, 22, 95, 29, 84, 81], ⟨478, true, (70329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 81, 87, 2, 34, 105, 102], ⟨17, true, (2201/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [56, 82, 88, 3, 22, 99, 47], ⟨127, true, (17913/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 83, 89, 4, 91, 19, 18], ⟨167, true, (129669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [56, 78, 90, 17, 34, 97], ⟨279, true, (9431/62500)⟩⟩]
def state8 : List Endpoint := [⟨279, true, (9431/62500)⟩, ⟨167, true, (129669/1000000)⟩, ⟨127, true, (17913/100000)⟩, ⟨17, true, (2201/15625)⟩, ⟨478, true, (70329/500000)⟩, ⟨467, true, (31963/250000)⟩, ⟨347, true, (190899/1000000)⟩, ⟨146, false, (73429/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [55, 81, 42, 84, 40, 116, 114], ⟨27, true, (136521/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 82, 43, 85, 114, 39, 112], ⟨37, true, (332971/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 83, 44, 86, 54, 95, 94], ⟨367, true, (102067/1000000)⟩⟩, ⟨.polynomial 47, [37, 80], ⟨48, true, (244677/1000000)⟩⟩, ⟨.polynomial 48, [117, 77], ⟨58, true, (87489/200000)⟩⟩, ⟨.polynomial 49, [43, 78], ⟨18, true, (122391/500000)⟩⟩, ⟨.polynomial 50, [86, 63], ⟨139, true, (181683/1000000)⟩⟩, ⟨.polynomial 51, [4, 20], ⟨35, true, (356549/500000)⟩⟩]
def state9 : List Endpoint := [⟨35, true, (356549/500000)⟩, ⟨139, true, (181683/1000000)⟩, ⟨18, true, (122391/500000)⟩, ⟨58, true, (87489/200000)⟩, ⟨48, true, (244677/1000000)⟩, ⟨367, true, (102067/1000000)⟩, ⟨37, true, (332971/1000000)⟩, ⟨27, true, (136521/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨35, true, (356549/500000)⟩, ⟨139, true, (181683/1000000)⟩, ⟨18, true, (122391/500000)⟩, ⟨58, true, (87489/200000)⟩, ⟨48, true, (244677/1000000)⟩, ⟨367, true, (102067/1000000)⟩, ⟨37, true, (332971/1000000)⟩, ⟨27, true, (136521/1000000)⟩, ⟨279, true, (9431/62500)⟩, ⟨167, true, (129669/1000000)⟩, ⟨127, true, (17913/100000)⟩, ⟨17, true, (2201/15625)⟩, ⟨478, true, (70329/500000)⟩, ⟨467, true, (31963/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨269, true, (75631/500000)⟩, ⟨579, true, (58877/500000)⟩, ⟨679, true, (51227/500000)⟩, ⟨568, true, (182789/1000000)⟩, ⟨468, true, (19079/125000)⟩, ⟨567, true, (104181/1000000)⟩, ⟨16, true, (6107/40000)⟩, ⟨56, true, (170061/500000)⟩, ⟨457, true, (22549/200000)⟩, ⟨179, true, (28193/250000)⟩, ⟨378, true, (68199/500000)⟩, ⟨267, true, (24521/250000)⟩, ⟨346, true, (126569/1000000)⟩, ⟨589, true, (59633/500000)⟩, ⟨59, true, (23093/200000)⟩, ⟨235, true, (389733/1000000)⟩, ⟨369, true, (121617/1000000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨247, true, (141/1000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨129, true, (108521/1000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 34, 37, 44, 51, 52, 53, 54, 58, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 119, 120, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [26, 17], ⟨289, true, (176847/250000)⟩⟩, ⟨.polynomial 53, [8, 82, 75], ⟨25, true, (322521/1000000)⟩⟩, ⟨.polynomial 54, [86, 34, 29], ⟨34, true, (46139/125000)⟩⟩, ⟨.polynomial 55, [87, 24, 71], ⟨13, true, (13547/40000)⟩⟩, ⟨.polynomial 56, [86, 85, 27], ⟨45, true, (59749/200000)⟩⟩, ⟨.polynomial 57, [87, 16, 68], ⟨14, true, (20429/62500)⟩⟩, ⟨.polynomial 58, [84, 32, 11], ⟨237, true, (293151/1000000)⟩⟩, ⟨.polynomial 59, [85, 22, 38], ⟨239, true, (365879/1000000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (365879/1000000)⟩, ⟨237, true, (293151/1000000)⟩, ⟨14, true, (20429/62500)⟩, ⟨45, true, (59749/200000)⟩, ⟨13, true, (13547/40000)⟩, ⟨34, true, (46139/125000)⟩, ⟨25, true, (322521/1000000)⟩, ⟨289, true, (176847/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [83, 81, 27], ⟨248, true, (42329/125000)⟩⟩, ⟨.polynomial 61, [42, 17, 71], ⟨249, true, (6014/15625)⟩⟩, ⟨.polynomial 62, [44, 83, 28], ⟨258, true, (199621/500000)⟩⟩, ⟨.polynomial 63, [36, 77, 69], ⟨389, true, (161199/500000)⟩⟩, ⟨.polynomial 64, [75, 25, 21], ⟨146, true, (350521/1000000)⟩⟩, ⟨.polynomial 65, [76, 25, 72], ⟨148, true, (163329/500000)⟩⟩, ⟨.polynomial 66, [75, 34, 23], ⟨156, true, (6537/20000)⟩⟩, ⟨.polynomial 67, [35, 31, 32], ⟨569, true, (324389/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (324389/1000000)⟩, ⟨156, true, (6537/20000)⟩, ⟨148, true, (163329/500000)⟩, ⟨146, true, (350521/1000000)⟩, ⟨389, true, (161199/500000)⟩, ⟨258, true, (199621/500000)⟩, ⟨249, true, (6014/15625)⟩, ⟨248, true, (42329/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [75, 40, 74], ⟨189, true, (74693/250000)⟩⟩, ⟨.polynomial 69, [17, 97, 13, 46, 68], ⟨15, true, (3969/31250)⟩⟩, ⟨.polynomial 1, [105, 9, 103, 94, 58], ⟨24, true, (216943/1000000)⟩⟩, ⟨.polynomial 2, [106, 18, 104, 54, 59], ⟨29, true, (29039/250000)⟩⟩, ⟨.polynomial 3, [95, 19, 10, 93, 65], ⟨269, true, (19333/125000)⟩⟩, ⟨.polynomial 4, [21, 91, 104, 93, 76], ⟨358, true, (24427/200000)⟩⟩, ⟨.polynomial 7, [22, 90, 106, 91, 75], ⟨356, true, (175973/1000000)⟩⟩, ⟨.polynomial 70, [19, 1, 106, 92, 77], ⟨138, true, (217501/1000000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (217501/1000000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨358, true, (24427/200000)⟩, ⟨269, true, (19333/125000)⟩, ⟨29, true, (29039/250000)⟩, ⟨24, true, (216943/1000000)⟩, ⟨15, true, (3969/31250)⟩, ⟨189, true, (74693/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [22, 96, 19, 54, 78], ⟨245, true, (8931/50000)⟩⟩, ⟨.polynomial 8, [25, 99, 106, 55, 82], ⟨357, true, (77587/500000)⟩⟩, ⟨.polynomial 12, [17, 54, 25, 91, 68], ⟨489, true, (64347/500000)⟩⟩, ⟨.polynomial 13, [7, 10, 107, 26, 75], ⟨129, true, (114711/1000000)⟩⟩, ⟨.polynomial 14, [20, 86, 27, 94, 65], ⟨279, true, (154713/1000000)⟩⟩, ⟨.polynomial 16, [105, 113, 16, 117, 104, 25, 84], ⟨126, true, (27443/200000)⟩⟩, ⟨.polynomial 72, [5, 109, 95, 116, 21, 52, 72], ⟨46, true, (10639/62500)⟩⟩, ⟨.polynomial 18, [27, 106, 99, 12, 115, 107, 78], ⟨16, true, (153231/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (153231/1000000)⟩, ⟨46, true, (10639/62500)⟩, ⟨126, true, (27443/200000)⟩, ⟨279, true, (154713/1000000)⟩, ⟨129, true, (114711/1000000)⟩, ⟨489, true, (64347/500000)⟩, ⟨357, true, (77587/500000)⟩, ⟨245, true, (8931/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 19, [90, 62, 20, 106, 98, 21, 73], ⟨378, true, (1099/8000)⟩⟩, ⟨.polynomial 20, [105, 119, 28, 111, 33, 108, 88], ⟨256, true, (7989/62500)⟩⟩, ⟨.polynomial 21, [31, 108, 106, 41, 29, 27, 88], ⟨247, true, (158517/1000000)⟩⟩, ⟨.polynomial 73, [106, 108, 22, 112, 103, 26, 75], ⟨346, true, (137117/1000000)⟩⟩, ⟨.polynomial 23, [111, 12, 109, 107, 27, 104, 82], ⟨468, true, (76609/500000)⟩⟩, ⟨.polynomial 24, [20, 115, 36, 105, 9, 104, 77], ⟨369, true, (63021/500000)⟩⟩, ⟨.polynomial 26, [29, 54, 11, 112, 37, 61, 82], ⟨578, true, (30029/200000)⟩⟩, ⟨.polynomial 74, [17, 7, 42, 107, 122, 24, 93], ⟨168, true, (171923/1000000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (171923/1000000)⟩, ⟨578, true, (30029/200000)⟩, ⟨369, true, (63021/500000)⟩, ⟨468, true, (76609/500000)⟩, ⟨346, true, (137117/1000000)⟩, ⟨247, true, (158517/1000000)⟩, ⟨256, true, (7989/62500)⟩, ⟨378, true, (1099/8000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨168, true, (171923/1000000)⟩, ⟨578, true, (30029/200000)⟩, ⟨369, true, (63021/500000)⟩, ⟨468, true, (76609/500000)⟩, ⟨346, true, (137117/1000000)⟩, ⟨247, true, (158517/1000000)⟩, ⟨256, true, (7989/62500)⟩, ⟨378, true, (1099/8000)⟩, ⟨16, true, (153231/1000000)⟩, ⟨46, true, (10639/62500)⟩, ⟨126, true, (27443/200000)⟩, ⟨279, true, (154713/1000000)⟩, ⟨129, true, (114711/1000000)⟩, ⟨357, true, (77587/500000)⟩, ⟨245, true, (8931/50000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨358, true, (24427/200000)⟩, ⟨269, true, (19333/125000)⟩, ⟨15, true, (3969/31250)⟩, ⟨189, true, (74693/250000)⟩, ⟨569, true, (324389/1000000)⟩, ⟨148, true, (163329/500000)⟩, ⟨14, true, (20429/62500)⟩, ⟨45, true, (59749/200000)⟩, ⟨13, true, (13547/40000)⟩, ⟨25, true, (322521/1000000)⟩, ⟨289, true, (176847/250000)⟩, ⟨35, true, (356549/500000)⟩, ⟨139, true, (181683/1000000)⟩, ⟨18, true, (122391/500000)⟩, ⟨58, true, (87489/200000)⟩, ⟨48, true, (244677/1000000)⟩, ⟨37, true, (332971/1000000)⟩, ⟨27, true, (136521/1000000)⟩, ⟨127, true, (17913/100000)⟩, ⟨146, false, (73429/100000)⟩, ⟨579, true, (58877/500000)⟩, ⟨179, true, (28193/250000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 23, 24, 26, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 50, 54, 56, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [27, 37, 18, 68, 24, 36, 40], ⟨79, true, (75413/500000)⟩⟩, ⟨.polynomial 30, [87, 10, 5], ⟨34, true, (400341/1000000)⟩⟩, ⟨.polynomial 75, [58, 88, 17], ⟨56, false, (606931/1000000)⟩⟩, ⟨.polynomial 31, [89, 11, 73], ⟨13, true, (339231/1000000)⟩⟩, ⟨.polynomial 32, [84, 81, 8], ⟨234, true, (323117/1000000)⟩⟩, ⟨.polynomial 33, [85, 11, 20], ⟨235, true, (396797/1000000)⟩⟩, ⟨.polynomial 34, [86, 16, 76], ⟨123, true, (64643/200000)⟩⟩, ⟨.polynomial 35, [87, 24, 9], ⟨239, true, (186853/500000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (186853/500000)⟩, ⟨123, true, (64643/200000)⟩, ⟨235, true, (396797/1000000)⟩, ⟨234, true, (323117/1000000)⟩, ⟨13, true, (339231/1000000)⟩, ⟨56, false, (606931/1000000)⟩, ⟨34, true, (400341/1000000)⟩, ⟨79, true, (75413/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [85, 83, 11], ⟨248, true, (169609/500000)⟩⟩, ⟨.polynomial 37, [14, 20, 73], ⟨249, true, (40623/100000)⟩⟩, ⟨.polynomial 76, [20, 85, 10], ⟨128, true, (201069/500000)⟩⟩, ⟨.polynomial 40, [24, 79, 47], ⟨359, true, (45741/125000)⟩⟩, ⟨.polynomial 41, [19, 80, 72], ⟨389, true, (2587/8000)⟩⟩, ⟨.polynomial 77, [76, 14, 74], ⟨158, true, (67229/200000)⟩⟩, ⟨.polynomial 43, [46, 68], ⟨78, true, (177693/1000000)⟩⟩, ⟨.polynomial 78, [35, 12], ⟨59, true, (131933/1000000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (131933/1000000)⟩, ⟨78, true, (177693/1000000)⟩, ⟨158, true, (67229/200000)⟩, ⟨389, true, (2587/8000)⟩, ⟨359, true, (45741/125000)⟩, ⟨128, true, (201069/500000)⟩, ⟨249, true, (40623/100000)⟩, ⟨248, true, (169609/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [4, 55], ⟨589, true, (33789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 93, 100, 50, 44, 11], ⟨357, true, (19521/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 94, 101, 51, 49, 9, 85], ⟨478, true, (74493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 94, 100, 107, 42, 33, 86], ⟨456, true, (149759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 90, 28, 106, 50, 36, 6], ⟨568, true, (196791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [75, 90, 102, 107, 43, 94, 42], ⟨146, true, (45797/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [76, 91, 103, 108, 104, 50, 41], ⟨169, true, (150401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [75, 87, 22, 107, 111, 100, 40], ⟨267, true, (99941/1000000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (99941/1000000)⟩, ⟨169, true, (150401/1000000)⟩, ⟨146, true, (45797/125000)⟩, ⟨568, true, (196791/1000000)⟩, ⟨456, true, (149759/1000000)⟩, ⟨478, true, (74493/500000)⟩, ⟨357, true, (19521/125000)⟩, ⟨589, true, (33789/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [76, 88, 23, 108, 109, 96, 11], ⟨378, true, (13987/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 26, 10, 108, 107, 87, 44], ⟨179, true, (57437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [76, 86, 25, 11, 49, 93, 92], ⟨457, true, (114841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 31, 104, 107, 52, 54, 50], ⟨56, true, (181083/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 32, 105, 108, 117, 24, 50], ⟨16, true, (160751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [78, 33, 106, 109, 105, 11, 2], ⟨567, true, (26249/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [78, 100, 40, 110, 21, 102, 51], ⟨468, true, (80341/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 101, 41, 111, 42, 99, 5], ⟨679, true, (104789/1000000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (104789/1000000)⟩, ⟨468, true, (80341/500000)⟩, ⟨567, true, (26249/250000)⟩, ⟨16, true, (160751/1000000)⟩, ⟨56, true, (181083/500000)⟩, ⟨457, true, (114841/1000000)⟩, ⟨179, true, (57437/500000)⟩, ⟨378, true, (13987/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 102, 42, 112, 58, 19, 51], ⟨689, true, (361523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [80, 2, 108, 110, 23, 59], ⟨269, true, (31537/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [79, 97, 68, 110, 29, 108, 107], ⟨347, true, (38461/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [80, 98, 69, 111, 112, 15, 13], ⟨467, true, (136137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [77, 100, 104, 1, 106, 14, 13], ⟨167, true, (137379/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [76, 97, 105, 12, 33, 66, 119], ⟨17, true, (75187/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [77, 98, 106, 13, 31, 27, 50], ⟨127, true, (931/5000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [78, 99, 107, 14, 31, 65], ⟨279, true, (77921/500000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (77921/500000)⟩, ⟨127, true, (931/5000)⟩, ⟨17, true, (75187/500000)⟩, ⟨167, true, (137379/1000000)⟩, ⟨467, true, (136137/1000000)⟩, ⟨347, true, (38461/200000)⟩, ⟨269, true, (31537/200000)⟩, ⟨689, true, (361523/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨279, true, (77921/500000)⟩, ⟨127, true, (931/5000)⟩, ⟨17, true, (75187/500000)⟩, ⟨167, true, (137379/1000000)⟩, ⟨467, true, (136137/1000000)⟩, ⟨269, true, (31537/200000)⟩, ⟨689, true, (361523/1000000)⟩, ⟨679, true, (104789/1000000)⟩, ⟨468, true, (80341/500000)⟩, ⟨567, true, (26249/250000)⟩, ⟨16, true, (160751/1000000)⟩, ⟨56, true, (181083/500000)⟩, ⟨457, true, (114841/1000000)⟩, ⟨179, true, (57437/500000)⟩, ⟨378, true, (13987/100000)⟩, ⟨267, true, (99941/1000000)⟩, ⟨568, true, (196791/1000000)⟩, ⟨478, true, (74493/500000)⟩, ⟨589, true, (33789/250000)⟩, ⟨59, true, (131933/1000000)⟩, ⟨248, true, (169609/500000)⟩, ⟨235, true, (396797/1000000)⟩, ⟨13, true, (339231/1000000)⟩, ⟨34, true, (400341/1000000)⟩, ⟨578, true, (30029/200000)⟩, ⟨369, true, (63021/500000)⟩, ⟨247, true, (158517/1000000)⟩, ⟨256, true, (7989/62500)⟩, ⟨129, true, (114711/1000000)⟩, ⟨356, true, (175973/1000000)⟩, ⟨189, true, (74693/250000)⟩, ⟨569, true, (324389/1000000)⟩, ⟨25, true, (322521/1000000)⟩, ⟨35, true, (356549/500000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 23, 24, 31, 34, 36, 38, 41, 42, 45, 46, 52, 55, 59, 60, 65, 67, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 3, 4, 62, 63, 59, 31], ⟨579, true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [36, 59, 25, 61, 33, 87, 85], ⟨27, true, (139933/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [37, 60, 26, 62, 35, 24, 84], ⟨37, true, (67803/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 61, 27, 63, 32, 70, 69], ⟨367, true, (102371/1000000)⟩⟩, ⟨.polynomial 47, [24, 59], ⟨48, true, (125831/500000)⟩⟩, ⟨.polynomial 48, [38, 56], ⟨58, true, (449483/1000000)⟩⟩, ⟨.polynomial 49, [28, 57], ⟨18, true, (251733/1000000)⟩⟩, ⟨.polynomial 50, [37, 43], ⟨139, true, (97279/500000)⟩⟩]
def state20 : List Endpoint := [⟨139, true, (97279/500000)⟩, ⟨18, true, (251733/1000000)⟩, ⟨58, true, (449483/1000000)⟩, ⟨48, true, (125831/500000)⟩, ⟨367, true, (102371/1000000)⟩, ⟨37, true, (67803/200000)⟩, ⟨27, true, (139933/1000000)⟩, ⟨579, true, (61153/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [4, 17], ⟨35, true, (714217/1000000)⟩⟩, ⟨.polynomial 52, [24, 16], ⟨289, true, (35579/50000)⟩⟩, ⟨.polynomial 53, [8, 90, 83], ⟨25, true, (325933/1000000)⟩⟩, ⟨.polynomial 55, [94, 21, 78], ⟨13, true, (346751/1000000)⟩⟩, ⟨.polynomial 56, [93, 92, 24], ⟨45, true, (300841/1000000)⟩⟩, ⟨.polynomial 57, [94, 15, 75], ⟨14, true, (168187/500000)⟩⟩, ⟨.polynomial 58, [91, 29, 10], ⟨237, true, (18457/62500)⟩⟩, ⟨.polynomial 59, [92, 20, 40], ⟨239, true, (376727/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (376727/1000000)⟩, ⟨237, true, (18457/62500)⟩, ⟨14, true, (168187/500000)⟩, ⟨45, true, (300841/1000000)⟩, ⟨13, true, (346751/1000000)⟩, ⟨25, true, (325933/1000000)⟩, ⟨289, true, (35579/50000)⟩, ⟨35, true, (714217/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [90, 88, 24], ⟨248, true, (173341/500000)⟩⟩, ⟨.polynomial 61, [43, 17, 78], ⟨249, true, (407359/1000000)⟩⟩, ⟨.polynomial 62, [45, 90, 34], ⟨258, true, (83523/200000)⟩⟩, ⟨.polynomial 63, [33, 84, 76], ⟨389, true, (32587/100000)⟩⟩, ⟨.polynomial 64, [82, 24, 23], ⟨146, true, (91629/250000)⟩⟩, ⟨.polynomial 65, [83, 38, 79], ⟨148, true, (167493/500000)⟩⟩, ⟨.polynomial 67, [31, 21, 29], ⟨569, true, (332091/1000000)⟩⟩, ⟨.polynomial 68, [81, 36, 80], ⟨189, true, (150437/500000)⟩⟩]
def state22 : List Endpoint := [⟨189, true, (150437/500000)⟩, ⟨569, true, (332091/1000000)⟩, ⟨148, true, (167493/500000)⟩, ⟨146, true, (91629/250000)⟩, ⟨389, true, (32587/100000)⟩, ⟨258, true, (83523/200000)⟩, ⟨249, true, (407359/1000000)⟩, ⟨248, true, (173341/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [15, 103, 12, 43, 74], ⟨15, true, (4223/31250)⟩⟩, ⟨.polynomial 2, [111, 15, 109, 53, 64], ⟨29, true, (23743/200000)⟩⟩, ⟨.polynomial 3, [100, 16, 8, 98, 70], ⟨269, true, (79219/500000)⟩⟩, ⟨.polynomial 4, [18, 96, 109, 98, 81], ⟨358, true, (122261/1000000)⟩⟩, ⟨.polynomial 7, [19, 95, 111, 96, 80], ⟨356, true, (176131/1000000)⟩⟩, ⟨.polynomial 71, [18, 100, 16, 50, 82], ⟨245, true, (91231/500000)⟩⟩, ⟨.polynomial 8, [21, 103, 110, 51, 86], ⟨357, true, (6253/40000)⟩⟩, ⟨.polynomial 12, [14, 49, 21, 95, 72], ⟨489, true, (8563/62500)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (8563/62500)⟩, ⟨357, true, (6253/40000)⟩, ⟨245, true, (91231/500000)⟩, ⟨356, true, (176131/1000000)⟩, ⟨358, true, (122261/1000000)⟩, ⟨269, true, (79219/500000)⟩, ⟨29, true, (23743/200000)⟩, ⟨15, true, (4223/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 13, [6, 8, 111, 22, 79], ⟨129, true, (58157/500000)⟩⟩, ⟨.polynomial 14, [17, 90, 23, 98, 69], ⟨279, true, (156881/1000000)⟩⟩, ⟨.polynomial 16, [109, 117, 13, 121, 108, 22, 88], ⟨126, true, (34981/250000)⟩⟩, ⟨.polynomial 72, [5, 113, 99, 120, 18, 46, 76], ⟨46, true, (183239/1000000)⟩⟩, ⟨.polynomial 19, [93, 57, 16, 109, 101, 17, 76], ⟨378, true, (35237/250000)⟩⟩, ⟨.polynomial 20, [108, 122, 24, 114, 28, 111, 91], ⟨256, true, (64093/500000)⟩⟩, ⟨.polynomial 21, [61, 111, 109, 36, 25, 23, 91], ⟨247, true, (2047/12500)⟩⟩, ⟨.polynomial 73, [109, 111, 18, 115, 106, 22, 78], ⟨346, true, (139821/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (139821/1000000)⟩, ⟨247, true, (2047/12500)⟩, ⟨256, true, (64093/500000)⟩, ⟨378, true, (35237/250000)⟩, ⟨46, true, (183239/1000000)⟩, ⟨126, true, (34981/250000)⟩, ⟨279, true, (156881/1000000)⟩, ⟨129, true, (58157/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (139821/1000000)⟩, ⟨247, true, (2047/12500)⟩, ⟨256, true, (64093/500000)⟩, ⟨378, true, (35237/250000)⟩, ⟨46, true, (183239/1000000)⟩, ⟨126, true, (34981/250000)⟩, ⟨279, true, (156881/1000000)⟩, ⟨129, true, (58157/500000)⟩, ⟨489, true, (8563/62500)⟩, ⟨357, true, (6253/40000)⟩, ⟨245, true, (91231/500000)⟩, ⟨356, true, (176131/1000000)⟩, ⟨358, true, (122261/1000000)⟩, ⟨269, true, (79219/500000)⟩, ⟨15, true, (4223/31250)⟩, ⟨189, true, (150437/500000)⟩, ⟨569, true, (332091/1000000)⟩, ⟨148, true, (167493/500000)⟩, ⟨248, true, (173341/500000)⟩, ⟨14, true, (168187/500000)⟩, ⟨45, true, (300841/1000000)⟩, ⟨13, true, (346751/1000000)⟩, ⟨25, true, (325933/1000000)⟩, ⟨289, true, (35579/50000)⟩, ⟨35, true, (714217/1000000)⟩, ⟨139, true, (97279/500000)⟩, ⟨18, true, (251733/1000000)⟩, ⟨58, true, (449483/1000000)⟩, ⟨48, true, (125831/500000)⟩, ⟨37, true, (67803/200000)⟩, ⟨27, true, (139933/1000000)⟩, ⟨579, true, (61153/500000)⟩, ⟨127, true, (931/5000)⟩, ⟨689, true, (361523/1000000)⟩, ⟨16, true, (160751/1000000)⟩, ⟨457, true, (114841/1000000)⟩, ⟨179, true, (57437/500000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 46, 50, 52, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [15, 80, 23, 70, 7, 69, 42], ⟨369, true, (12693/100000)⟩⟩, ⟨.polynomial 26, [19, 32, 9, 77, 24, 36, 47], ⟨578, true, (3123/20000)⟩⟩, ⟨.polynomial 79, [23, 35, 27, 83, 84, 71, 55], ⟨168, true, (183243/1000000)⟩⟩, ⟨.polynomial 28, [27, 39, 17, 71, 24, 34, 43], ⟨79, true, (31287/200000)⟩⟩, ⟨.polynomial 30, [90, 8, 4], ⟨34, true, (20803/50000)⟩⟩, ⟨.polynomial 75, [61, 91, 16], ⟨56, false, (606773/1000000)⟩⟩, ⟨.polynomial 32, [86, 83, 6], ⟨234, true, (325821/1000000)⟩⟩, ⟨.polynomial 33, [87, 9, 18], ⟨235, true, (397317/1000000)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (397317/1000000)⟩, ⟨234, true, (325821/1000000)⟩, ⟨56, false, (606773/1000000)⟩, ⟨34, true, (20803/50000)⟩, ⟨79, true, (31287/200000)⟩, ⟨168, true, (183243/1000000)⟩, ⟨578, true, (3123/20000)⟩, ⟨369, true, (12693/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [88, 13, 78], ⟨123, true, (81481/250000)⟩⟩, ⟨.polynomial 35, [89, 22, 8], ⟨239, true, (5912/15625)⟩⟩, ⟨.polynomial 76, [15, 85, 7], ⟨128, true, (416167/1000000)⟩⟩, ⟨.polynomial 40, [20, 79, 42], ⟨359, true, (371631/1000000)⟩⟩, ⟨.polynomial 41, [15, 80, 72], ⟨389, true, (81737/250000)⟩⟩, ⟨.polynomial 77, [76, 11, 74], ⟨158, true, (6843/20000)⟩⟩, ⟨.polynomial 43, [43, 68], ⟨78, true, (180919/1000000)⟩⟩, ⟨.polynomial 78, [31, 9], ⟨59, true, (135117/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (135117/1000000)⟩, ⟨78, true, (180919/1000000)⟩, ⟨158, true, (6843/20000)⟩, ⟨389, true, (81737/250000)⟩, ⟨359, true, (371631/1000000)⟩, ⟨128, true, (416167/1000000)⟩, ⟨239, true, (5912/15625)⟩, ⟨123, true, (81481/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [4, 55], ⟨589, true, (137263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [76, 93, 100, 47, 12, 10, 91], ⟨347, true, (4839/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 94, 101, 48, 46, 36, 85], ⟨478, true, (151019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 94, 100, 107, 39, 29, 86], ⟨456, true, (30183/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 90, 54, 106, 47, 32, 6], ⟨568, true, (99713/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [75, 90, 102, 107, 40, 94, 38], ⟨146, true, (373311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [76, 91, 103, 108, 104, 47, 37], ⟨169, true, (153321/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [75, 87, 19, 107, 111, 100, 36], ⟨267, true, (50183/500000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (50183/500000)⟩, ⟨169, true, (153321/1000000)⟩, ⟨146, true, (373311/1000000)⟩, ⟨568, true, (99713/500000)⟩, ⟨456, true, (30183/200000)⟩, ⟨478, true, (151019/1000000)⟩, ⟨347, true, (4839/25000)⟩, ⟨589, true, (137263/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 22, 9, 107, 106, 86, 39], ⟨179, true, (57549/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [75, 85, 21, 10, 45, 92, 91], ⟨457, true, (14383/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [75, 26, 103, 106, 48, 50, 46], ⟨56, true, (729/2000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [76, 27, 104, 107, 116, 48, 46], ⟨16, true, (81577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [76, 98, 33, 108, 46, 100, 45], ⟨468, true, (162909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 99, 34, 109, 35, 97, 4], ⟨679, true, (52563/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [78, 100, 35, 110, 53, 17, 45], ⟨689, true, (364333/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [78, 2, 106, 108, 107, 5, 29], ⟨567, true, (52533/500000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (52533/500000)⟩, ⟨689, true, (364333/1000000)⟩, ⟨679, true, (52563/500000)⟩, ⟨468, true, (162909/1000000)⟩, ⟨16, true, (81577/500000)⟩, ⟨56, true, (729/2000)⟩, ⟨457, true, (14383/125000)⟩, ⟨179, true, (57549/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [77, 95, 64, 108, 109, 12, 10], ⟨467, true, (68833/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 97, 101, 15, 103, 11, 10], ⟨167, true, (138939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [73, 94, 102, 37, 55, 60, 116], ⟨17, true, (7623/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [74, 95, 103, 38, 26, 24, 42], ⟨127, true, (94877/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [75, 96, 104, 39, 26, 59], ⟨279, true, (78559/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [74, 3, 4, 102, 103, 99, 53], ⟨579, true, (123281/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [76, 99, 36, 101, 60, 127, 125], ⟨27, true, (140319/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [77, 100, 37, 102, 63, 60, 124], ⟨37, true, (341007/1000000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (341007/1000000)⟩, ⟨27, true, (140319/1000000)⟩, ⟨579, true, (123281/1000000)⟩, ⟨279, true, (78559/500000)⟩, ⟨127, true, (94877/500000)⟩, ⟨17, true, (7623/50000)⟩, ⟨167, true, (138939/1000000)⟩, ⟨467, true, (68833/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨37, true, (341007/1000000)⟩, ⟨27, true, (140319/1000000)⟩, ⟨579, true, (123281/1000000)⟩, ⟨279, true, (78559/500000)⟩, ⟨127, true, (94877/500000)⟩, ⟨17, true, (7623/50000)⟩, ⟨567, true, (52533/500000)⟩, ⟨689, true, (364333/1000000)⟩, ⟨679, true, (52563/500000)⟩, ⟨468, true, (162909/1000000)⟩, ⟨16, true, (81577/500000)⟩, ⟨56, true, (729/2000)⟩, ⟨457, true, (14383/125000)⟩, ⟨179, true, (57549/500000)⟩, ⟨267, true, (50183/500000)⟩, ⟨146, true, (373311/1000000)⟩, ⟨568, true, (99713/500000)⟩, ⟨478, true, (151019/1000000)⟩, ⟨589, true, (137263/1000000)⟩, ⟨59, true, (135117/1000000)⟩, ⟨389, true, (81737/250000)⟩, ⟨235, true, (397317/1000000)⟩, ⟨34, true, (20803/50000)⟩, ⟨578, true, (3123/20000)⟩, ⟨247, true, (2047/12500)⟩, ⟨256, true, (64093/500000)⟩, ⟨129, true, (58157/500000)⟩, ⟨356, true, (176131/1000000)⟩, ⟨189, true, (150437/500000)⟩, ⟨248, true, (173341/500000)⟩, ⟨13, true, (346751/1000000)⟩, ⟨35, true, (714217/1000000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 27, 32, 35, 38, 41, 42, 47, 51, 55, 58, 61, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 56, 23, 58, 27, 65, 64], ⟨367, true, (102389/1000000)⟩⟩, ⟨.polynomial 47, [30, 54], ⟨48, true, (257199/1000000)⟩⟩, ⟨.polynomial 48, [33, 51], ⟨58, true, (112547/250000)⟩⟩, ⟨.polynomial 49, [33, 52], ⟨18, true, (128657/500000)⟩⟩, ⟨.polynomial 50, [32, 38], ⟨139, true, (195927/1000000)⟩⟩, ⟨.polynomial 51, [4, 11], ⟨35, true, (142861/200000)⟩⟩, ⟨.polynomial 52, [20, 14], ⟨289, true, (356171/500000)⟩⟩, ⟨.polynomial 53, [8, 85, 78], ⟨25, true, (326319/1000000)⟩⟩]
def state30 : List Endpoint := [⟨25, true, (326319/1000000)⟩, ⟨289, true, (356171/500000)⟩, ⟨35, true, (142861/200000)⟩, ⟨139, true, (195927/1000000)⟩, ⟨18, true, (128657/500000)⟩, ⟨58, true, (112547/250000)⟩, ⟨48, true, (257199/1000000)⟩, ⟨367, true, (102389/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [89, 18, 73], ⟨13, true, (174577/500000)⟩⟩, ⟨.polynomial 56, [88, 87, 21], ⟨45, true, (37633/125000)⟩⟩, ⟨.polynomial 57, [89, 15, 70], ⟨14, true, (16923/50000)⟩⟩, ⟨.polynomial 58, [86, 25, 10], ⟨237, true, (59151/200000)⟩⟩, ⟨.polynomial 60, [84, 82, 21], ⟨248, true, (348909/1000000)⟩⟩, ⟨.polynomial 61, [37, 16, 72], ⟨249, true, (206939/500000)⟩⟩, ⟨.polynomial 62, [39, 84, 30], ⟨258, true, (105153/250000)⟩⟩, ⟨.polynomial 65, [75, 32, 71], ⟨148, true, (337019/1000000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (337019/1000000)⟩, ⟨258, true, (105153/250000)⟩, ⟨249, true, (206939/500000)⟩, ⟨248, true, (348909/1000000)⟩, ⟨237, true, (59151/200000)⟩, ⟨14, true, (16923/50000)⟩, ⟨45, true, (37633/125000)⟩, ⟨13, true, (174577/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 67, [22, 18, 24], ⟨569, true, (333473/1000000)⟩⟩, ⟨.polynomial 68, [73, 30, 72], ⟨189, true, (150549/500000)⟩⟩, ⟨.polynomial 69, [12, 95, 9, 37, 66], ⟨15, true, (136867/1000000)⟩⟩, ⟨.polynomial 2, [103, 12, 101, 45, 56], ⟨29, true, (59671/500000)⟩⟩, ⟨.polynomial 3, [92, 13, 6, 90, 62], ⟨269, true, (159469/1000000)⟩⟩, ⟨.polynomial 4, [15, 88, 101, 90, 73], ⟨358, true, (122271/1000000)⟩⟩, ⟨.polynomial 7, [16, 87, 103, 88, 72], ⟨356, true, (11009/62500)⟩⟩, ⟨.polynomial 71, [15, 92, 13, 44, 74], ⟨245, true, (182797/1000000)⟩⟩]
def state32 : List Endpoint := [⟨245, true, (182797/1000000)⟩, ⟨356, true, (11009/62500)⟩, ⟨358, true, (122271/1000000)⟩, ⟨269, true, (159469/1000000)⟩, ⟨29, true, (59671/500000)⟩, ⟨15, true, (136867/1000000)⟩, ⟨189, true, (150549/500000)⟩, ⟨569, true, (333473/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [18, 95, 102, 45, 78], ⟨357, true, (156411/1000000)⟩⟩, ⟨.polynomial 12, [12, 43, 18, 87, 64], ⟨489, true, (2767/20000)⟩⟩, ⟨.polynomial 13, [6, 8, 103, 19, 71], ⟨129, true, (729/6250)⟩⟩, ⟨.polynomial 16, [100, 108, 42, 112, 99, 18, 79], ⟨126, true, (140959/1000000)⟩⟩, ⟨.polynomial 72, [4, 104, 90, 111, 15, 39, 67], ⟨46, true, (92621/500000)⟩⟩, ⟨.polynomial 19, [84, 50, 49, 100, 92, 14, 67], ⟨378, true, (35379/250000)⟩⟩, ⟨.polynomial 20, [99, 113, 20, 105, 24, 102, 82], ⟨256, true, (128221/1000000)⟩⟩, ⟨.polynomial 21, [53, 102, 100, 32, 21, 19, 82], ⟨247, true, (165711/1000000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (165711/1000000)⟩, ⟨256, true, (128221/1000000)⟩, ⟨378, true, (35379/250000)⟩, ⟨46, true, (92621/500000)⟩, ⟨126, true, (140959/1000000)⟩, ⟨129, true, (729/6250)⟩, ⟨489, true, (2767/20000)⟩, ⟨357, true, (156411/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 73, [100, 102, 47, 106, 97, 19, 69], ⟨346, true, (28167/200000)⟩⟩, ⟨.polynomial 24, [15, 108, 26, 98, 6, 97, 70], ⟨369, true, (63539/500000)⟩⟩, ⟨.polynomial 26, [21, 36, 8, 105, 27, 46, 75], ⟨578, true, (157273/1000000)⟩⟩, ⟨.polynomial 79, [26, 42, 30, 111, 112, 99, 83], ⟨168, true, (297/1600)⟩⟩, ⟨.polynomial 28, [30, 49, 17, 99, 27, 38, 71], ⟨79, true, (157537/1000000)⟩⟩, ⟨.polynomial 30, [118, 8, 4], ⟨34, true, (419077/1000000)⟩⟩, ⟨.polynomial 75, [89, 119, 15], ⟨56, false, (15169/25000)⟩⟩, ⟨.polynomial 32, [114, 111, 6], ⟨234, true, (65367/200000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (65367/200000)⟩, ⟨56, false, (15169/25000)⟩, ⟨34, true, (419077/1000000)⟩, ⟨79, true, (157537/1000000)⟩, ⟨168, true, (297/1600)⟩, ⟨578, true, (157273/1000000)⟩, ⟨369, true, (63539/500000)⟩, ⟨346, true, (28167/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨234, true, (65367/200000)⟩, ⟨56, false, (15169/25000)⟩, ⟨34, true, (419077/1000000)⟩, ⟨79, true, (157537/1000000)⟩, ⟨168, true, (297/1600)⟩, ⟨578, true, (157273/1000000)⟩, ⟨369, true, (63539/500000)⟩, ⟨346, true, (28167/200000)⟩, ⟨247, true, (165711/1000000)⟩, ⟨256, true, (128221/1000000)⟩, ⟨378, true, (35379/250000)⟩, ⟨126, true, (140959/1000000)⟩, ⟨129, true, (729/6250)⟩, ⟨357, true, (156411/1000000)⟩, ⟨245, true, (182797/1000000)⟩, ⟨356, true, (11009/62500)⟩, ⟨358, true, (122271/1000000)⟩, ⟨269, true, (159469/1000000)⟩, ⟨189, true, (150549/500000)⟩, ⟨569, true, (333473/1000000)⟩, ⟨148, true, (337019/1000000)⟩, ⟨248, true, (348909/1000000)⟩, ⟨14, true, (16923/50000)⟩, ⟨45, true, (37633/125000)⟩, ⟨13, true, (174577/500000)⟩, ⟨25, true, (326319/1000000)⟩, ⟨289, true, (356171/500000)⟩, ⟨35, true, (142861/200000)⟩, ⟨139, true, (195927/1000000)⟩, ⟨18, true, (128657/500000)⟩, ⟨58, true, (112547/250000)⟩, ⟨48, true, (257199/1000000)⟩, ⟨37, true, (341007/1000000)⟩, ⟨27, true, (140319/1000000)⟩, ⟨579, true, (123281/1000000)⟩, ⟨127, true, (94877/500000)⟩, ⟨16, true, (81577/500000)⟩, ⟨179, true, (57549/500000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 50, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [81, 9, 15], ⟨235, true, (79473/200000)⟩⟩, ⟨.polynomial 34, [82, 12, 72], ⟨123, true, (326959/1000000)⟩⟩, ⟨.polynomial 35, [83, 19, 8], ⟨239, true, (379547/1000000)⟩⟩, ⟨.polynomial 76, [14, 79, 7], ⟨128, true, (6556/15625)⟩⟩, ⟨.polynomial 40, [17, 73, 38], ⟨359, true, (93173/250000)⟩⟩, ⟨.polynomial 41, [15, 74, 66], ⟨389, true, (81879/250000)⟩⟩, ⟨.polynomial 77, [70, 11, 68], ⟨158, true, (343273/1000000)⟩⟩, ⟨.polynomial 43, [39, 62], ⟨78, true, (90991/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (90991/500000)⟩, ⟨158, true, (343273/1000000)⟩, ⟨389, true, (81879/250000)⟩, ⟨359, true, (93173/250000)⟩, ⟨128, true, (6556/15625)⟩, ⟨239, true, (379547/1000000)⟩, ⟨123, true, (326959/1000000)⟩, ⟨235, true, (79473/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 78, [27, 9], ⟨59, true, (33921/250000)⟩⟩, ⟨.polynomial 45, [4, 49], ⟨589, true, (27531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [70, 87, 94, 43, 12, 10, 85], ⟨347, true, (194127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 88, 95, 44, 42, 32, 79], ⟨478, true, (152111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 88, 94, 101, 35, 26, 80], ⟨456, true, (9439/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 84, 49, 100, 43, 29, 6], ⟨568, true, (199691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 85, 50, 101, 17, 83, 51], ⟨679, true, (105219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 85, 97, 102, 37, 89, 35], ⟨146, true, (187479/500000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (187479/500000)⟩, ⟨679, true, (105219/1000000)⟩, ⟨568, true, (199691/1000000)⟩, ⟨456, true, (9439/62500)⟩, ⟨478, true, (152111/1000000)⟩, ⟨347, true, (194127/1000000)⟩, ⟨589, true, (27531/200000)⟩, ⟨59, true, (33921/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 86, 98, 103, 99, 44, 34], ⟨169, true, (153631/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [70, 82, 20, 102, 106, 95, 34], ⟨267, true, (50241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 23, 10, 102, 101, 81, 36], ⟨179, true, (115121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 80, 22, 11, 42, 87, 86], ⟨457, true, (7193/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 27, 98, 101, 45, 47, 43], ⟨56, true, (182389/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 28, 99, 102, 111, 45, 43], ⟨16, true, (40947/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 93, 33, 103, 43, 95, 42], ⟨468, true, (16351/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 94, 34, 104, 49, 17, 41], ⟨689, true, (91187/250000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (91187/250000)⟩, ⟨468, true, (16351/100000)⟩, ⟨16, true, (40947/250000)⟩, ⟨56, true, (182389/500000)⟩, ⟨457, true, (7193/62500)⟩, ⟨179, true, (115121/1000000)⟩, ⟨267, true, (50241/500000)⟩, ⟨169, true, (153631/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [72, 1, 100, 102, 101, 4, 29], ⟨567, true, (26307/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [71, 89, 60, 102, 103, 12, 9], ⟨467, true, (138127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 91, 95, 15, 97, 10, 9], ⟨167, true, (139241/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [67, 88, 96, 37, 51, 56, 110], ⟨17, true, (153611/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [68, 89, 97, 38, 26, 24, 40], ⟨127, true, (190627/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [69, 90, 98, 39, 26, 55], ⟨279, true, (78699/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 3, 4, 96, 97, 93, 49], ⟨579, true, (1929/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [70, 93, 36, 95, 56, 121, 119], ⟨27, true, (70181/500000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (70181/500000)⟩, ⟨579, true, (1929/15625)⟩, ⟨279, true, (78699/500000)⟩, ⟨127, true, (190627/1000000)⟩, ⟨17, true, (153611/1000000)⟩, ⟨167, true, (139241/1000000)⟩, ⟨467, true, (138127/1000000)⟩, ⟨567, true, (26307/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨27, true, (70181/500000)⟩, ⟨579, true, (1929/15625)⟩, ⟨279, true, (78699/500000)⟩, ⟨127, true, (190627/1000000)⟩, ⟨17, true, (153611/1000000)⟩, ⟨567, true, (26307/250000)⟩, ⟨689, true, (91187/250000)⟩, ⟨468, true, (16351/100000)⟩, ⟨16, true, (40947/250000)⟩, ⟨56, true, (182389/500000)⟩, ⟨457, true, (7193/62500)⟩, ⟨179, true, (115121/1000000)⟩, ⟨267, true, (50241/500000)⟩, ⟨146, true, (187479/500000)⟩, ⟨679, true, (105219/1000000)⟩, ⟨568, true, (199691/1000000)⟩, ⟨478, true, (152111/1000000)⟩, ⟨589, true, (27531/200000)⟩, ⟨59, true, (33921/250000)⟩, ⟨389, true, (81879/250000)⟩, ⟨235, true, (79473/200000)⟩, ⟨34, true, (419077/1000000)⟩, ⟨578, true, (157273/1000000)⟩, ⟨247, true, (165711/1000000)⟩, ⟨256, true, (128221/1000000)⟩, ⟨129, true, (729/6250)⟩, ⟨356, true, (11009/62500)⟩, ⟨189, true, (150549/500000)⟩, ⟨248, true, (348909/1000000)⟩, ⟨13, true, (174577/500000)⟩, ⟨35, true, (142861/200000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 26, 31, 34, 37, 40, 41, 44, 47, 50, 53, 56, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 55, 22, 57, 30, 29, 79], ⟨37, true, (5337/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 56, 23, 58, 27, 65, 64], ⟨367, true, (102391/1000000)⟩⟩, ⟨.polynomial 47, [30, 54], ⟨48, true, (258851/1000000)⟩⟩, ⟨.polynomial 48, [33, 51], ⟨58, true, (112561/250000)⟩⟩, ⟨.polynomial 49, [33, 52], ⟨18, true, (259097/1000000)⟩⟩, ⟨.polynomial 50, [32, 38], ⟨139, true, (196073/1000000)⟩⟩, ⟨.polynomial 51, [4, 11], ⟨35, true, (714469/1000000)⟩⟩, ⟨.polynomial 52, [19, 21], ⟨289, true, (712551/1000000)⟩⟩]
def state39 : List Endpoint := [⟨289, true, (712551/1000000)⟩, ⟨35, true, (714469/1000000)⟩, ⟨139, true, (196073/1000000)⟩, ⟨18, true, (259097/1000000)⟩, ⟨58, true, (112561/250000)⟩, ⟨48, true, (258851/1000000)⟩, ⟨367, true, (102391/1000000)⟩, ⟨37, true, (5337/15625)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [8, 85, 78], ⟨25, true, (163181/500000)⟩⟩, ⟨.polynomial 55, [89, 17, 73], ⟨13, true, (87447/250000)⟩⟩, ⟨.polynomial 56, [88, 87, 20], ⟨45, true, (9409/31250)⟩⟩, ⟨.polynomial 57, [89, 15, 70], ⟨14, true, (339611/1000000)⟩⟩, ⟨.polynomial 58, [86, 24, 10], ⟨237, true, (295873/1000000)⟩⟩, ⟨.polynomial 60, [84, 82, 20], ⟨248, true, (34951/100000)⟩⟩, ⟨.polynomial 61, [37, 16, 72], ⟨249, true, (416109/1000000)⟩⟩, ⟨.polynomial 62, [39, 84, 30], ⟨258, true, (26307/62500)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (26307/62500)⟩, ⟨249, true, (416109/1000000)⟩, ⟨248, true, (34951/100000)⟩, ⟨237, true, (295873/1000000)⟩, ⟨14, true, (339611/1000000)⟩, ⟨45, true, (9409/31250)⟩, ⟨13, true, (87447/250000)⟩, ⟨25, true, (163181/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 65, [75, 32, 71], ⟨148, true, (338111/1000000)⟩⟩, ⟨.polynomial 67, [22, 18, 31], ⟨569, true, (333903/1000000)⟩⟩, ⟨.polynomial 68, [73, 29, 72], ⟨189, true, (301121/1000000)⟩⟩, ⟨.polynomial 69, [12, 95, 9, 37, 66], ⟨15, true, (34307/250000)⟩⟩, ⟨.polynomial 2, [103, 12, 101, 45, 56], ⟨29, true, (4779/40000)⟩⟩, ⟨.polynomial 3, [92, 13, 6, 90, 62], ⟨269, true, (31963/200000)⟩⟩, ⟨.polynomial 4, [15, 88, 101, 90, 73], ⟨358, true, (12229/100000)⟩⟩, ⟨.polynomial 7, [16, 87, 103, 88, 72], ⟨356, true, (176167/1000000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (176167/1000000)⟩, ⟨358, true, (12229/100000)⟩, ⟨269, true, (31963/200000)⟩, ⟨29, true, (4779/40000)⟩, ⟨15, true, (34307/250000)⟩, ⟨189, true, (301121/1000000)⟩, ⟨569, true, (333903/1000000)⟩, ⟨148, true, (338111/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [15, 92, 13, 44, 74], ⟨245, true, (18283/100000)⟩⟩, ⟨.polynomial 8, [18, 95, 102, 45, 78], ⟨357, true, (156441/1000000)⟩⟩, ⟨.polynomial 12, [12, 43, 18, 87, 64], ⟨489, true, (138639/1000000)⟩⟩, ⟨.polynomial 13, [6, 8, 103, 19, 71], ⟨129, true, (116711/1000000)⟩⟩, ⟨.polynomial 16, [100, 108, 41, 112, 99, 18, 79], ⟨126, true, (4413/31250)⟩⟩, ⟨.polynomial 72, [4, 104, 90, 111, 15, 38, 67], ⟨46, true, (185629/1000000)⟩⟩, ⟨.polynomial 19, [84, 50, 49, 100, 92, 14, 67], ⟨378, true, (14163/100000)⟩⟩, ⟨.polynomial 20, [99, 113, 20, 105, 24, 102, 82], ⟨256, true, (64121/500000)⟩⟩]
def state42 : List Endpoint := [⟨256, true, (64121/500000)⟩, ⟨378, true, (14163/100000)⟩, ⟨46, true, (185629/1000000)⟩, ⟨126, true, (4413/31250)⟩, ⟨129, true, (116711/1000000)⟩, ⟨489, true, (138639/1000000)⟩, ⟨357, true, (156441/1000000)⟩, ⟨245, true, (18283/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 21, [53, 102, 100, 32, 21, 19, 82], ⟨247, true, (166087/1000000)⟩⟩, ⟨.polynomial 73, [100, 102, 46, 106, 97, 19, 69], ⟨346, true, (4409/31250)⟩⟩, ⟨.polynomial 24, [15, 108, 26, 98, 6, 97, 70], ⟨369, true, (15889/125000)⟩⟩, ⟨.polynomial 26, [21, 36, 8, 105, 27, 45, 75], ⟨578, true, (31501/200000)⟩⟩, ⟨.polynomial 79, [26, 42, 30, 111, 112, 99, 83], ⟨168, true, (37219/200000)⟩⟩, ⟨.polynomial 28, [30, 48, 17, 99, 27, 38, 71], ⟨79, true, (6311/40000)⟩⟩, ⟨.polynomial 30, [118, 8, 4], ⟨34, true, (419717/1000000)⟩⟩, ⟨.polynomial 75, [89, 119, 15], ⟨56, false, (606737/1000000)⟩⟩]
def state43 : List Endpoint := [⟨56, false, (606737/1000000)⟩, ⟨34, true, (419717/1000000)⟩, ⟨79, true, (6311/40000)⟩, ⟨168, true, (37219/200000)⟩, ⟨578, true, (31501/200000)⟩, ⟨369, true, (15889/125000)⟩, ⟨346, true, (4409/31250)⟩, ⟨247, true, (166087/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨56, false, (606737/1000000)⟩, ⟨34, true, (419717/1000000)⟩, ⟨79, true, (6311/40000)⟩, ⟨168, true, (37219/200000)⟩, ⟨578, true, (31501/200000)⟩, ⟨369, true, (15889/125000)⟩, ⟨346, true, (4409/31250)⟩, ⟨247, true, (166087/1000000)⟩, ⟨256, true, (64121/500000)⟩, ⟨378, true, (14163/100000)⟩, ⟨126, true, (4413/31250)⟩, ⟨129, true, (116711/1000000)⟩, ⟨357, true, (156441/1000000)⟩, ⟨245, true, (18283/100000)⟩, ⟨356, true, (176167/1000000)⟩, ⟨358, true, (12229/100000)⟩, ⟨269, true, (31963/200000)⟩, ⟨189, true, (301121/1000000)⟩, ⟨569, true, (333903/1000000)⟩, ⟨148, true, (338111/1000000)⟩, ⟨248, true, (34951/100000)⟩, ⟨14, true, (339611/1000000)⟩, ⟨45, true, (9409/31250)⟩, ⟨13, true, (87447/250000)⟩, ⟨25, true, (163181/500000)⟩, ⟨289, true, (712551/1000000)⟩, ⟨35, true, (714469/1000000)⟩, ⟨139, true, (196073/1000000)⟩, ⟨18, true, (259097/1000000)⟩, ⟨58, true, (112561/250000)⟩, ⟨48, true, (258851/1000000)⟩, ⟨37, true, (5337/15625)⟩, ⟨27, true, (70181/500000)⟩, ⟨579, true, (1929/15625)⟩, ⟨127, true, (190627/1000000)⟩, ⟨16, true, (40947/250000)⟩, ⟨179, true, (115121/1000000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 48, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [80, 77, 6], ⟨234, true, (20443/62500)⟩⟩, ⟨.polynomial 33, [81, 9, 15], ⟨235, true, (397409/1000000)⟩⟩, ⟨.polynomial 34, [82, 12, 72], ⟨123, true, (20451/62500)⟩⟩, ⟨.polynomial 35, [83, 19, 8], ⟨239, true, (379927/1000000)⟩⟩, ⟨.polynomial 76, [14, 79, 7], ⟨128, true, (420311/1000000)⟩⟩, ⟨.polynomial 40, [17, 73, 38], ⟨359, true, (372897/1000000)⟩⟩, ⟨.polynomial 41, [15, 74, 66], ⟨389, true, (32763/100000)⟩⟩, ⟨.polynomial 77, [70, 11, 68], ⟨158, true, (68701/200000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (68701/200000)⟩, ⟨389, true, (32763/100000)⟩, ⟨359, true, (372897/1000000)⟩, ⟨128, true, (420311/1000000)⟩, ⟨239, true, (379927/1000000)⟩, ⟨123, true, (20451/62500)⟩, ⟨235, true, (397409/1000000)⟩, ⟨234, true, (20443/62500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 43, [39, 62], ⟨78, true, (182281/1000000)⟩⟩, ⟨.polynomial 78, [27, 9], ⟨59, true, (67933/500000)⟩⟩, ⟨.polynomial 45, [4, 49], ⟨589, true, (13773/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [70, 87, 94, 43, 12, 10, 85], ⟨347, true, (194253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 88, 95, 44, 42, 32, 79], ⟨478, true, (38107/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 88, 94, 101, 35, 26, 80], ⟨456, true, (30207/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 84, 49, 100, 43, 29, 6], ⟨568, true, (39949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 85, 50, 101, 17, 83, 51], ⟨679, true, (21051/200000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (21051/200000)⟩, ⟨568, true, (39949/200000)⟩, ⟨456, true, (30207/200000)⟩, ⟨478, true, (38107/250000)⟩, ⟨347, true, (194253/1000000)⟩, ⟨589, true, (13773/100000)⟩, ⟨59, true, (67933/500000)⟩, ⟨78, true, (182281/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 85, 97, 102, 37, 89, 35], ⟨146, true, (375849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [71, 86, 98, 103, 99, 44, 34], ⟨169, true, (2401/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [70, 82, 20, 102, 106, 95, 34], ⟨267, true, (100521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 23, 10, 102, 101, 81, 36], ⟨179, true, (28781/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 80, 22, 11, 42, 87, 86], ⟨457, true, (11509/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 27, 98, 101, 45, 47, 43], ⟨56, true, (72967/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 28, 99, 102, 111, 45, 43], ⟨16, true, (4101/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 93, 33, 103, 43, 95, 42], ⟨468, true, (163749/1000000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (163749/1000000)⟩, ⟨16, true, (4101/25000)⟩, ⟨56, true, (72967/200000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨267, true, (100521/1000000)⟩, ⟨169, true, (2401/15625)⟩, ⟨146, true, (375849/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 94, 34, 104, 49, 17, 41], ⟨689, true, (364827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [72, 1, 100, 102, 101, 4, 29], ⟨567, true, (105261/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [71, 89, 60, 102, 103, 12, 9], ⟨467, true, (138291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 91, 95, 15, 97, 10, 9], ⟨167, true, (139359/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [67, 88, 96, 37, 51, 56, 110], ⟨17, true, (153959/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [68, 89, 97, 38, 26, 24, 40], ⟨127, true, (9541/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [69, 90, 98, 39, 26, 55], ⟨279, true, (157483/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 3, 4, 96, 97, 93, 49], ⟨579, true, (123511/1000000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (123511/1000000)⟩, ⟨279, true, (157483/1000000)⟩, ⟨127, true, (9541/50000)⟩, ⟨17, true, (153959/1000000)⟩, ⟨167, true, (139359/1000000)⟩, ⟨467, true, (138291/1000000)⟩, ⟨567, true, (105261/1000000)⟩, ⟨689, true, (364827/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (123511/1000000)⟩, ⟨279, true, (157483/1000000)⟩, ⟨127, true, (9541/50000)⟩, ⟨17, true, (153959/1000000)⟩, ⟨567, true, (105261/1000000)⟩, ⟨689, true, (364827/1000000)⟩, ⟨468, true, (163749/1000000)⟩, ⟨16, true, (4101/25000)⟩, ⟨56, true, (72967/200000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨267, true, (100521/1000000)⟩, ⟨146, true, (375849/1000000)⟩, ⟨679, true, (21051/200000)⟩, ⟨568, true, (39949/200000)⟩, ⟨478, true, (38107/250000)⟩, ⟨589, true, (13773/100000)⟩, ⟨59, true, (67933/500000)⟩, ⟨389, true, (32763/100000)⟩, ⟨235, true, (397409/1000000)⟩, ⟨34, true, (419717/1000000)⟩, ⟨578, true, (31501/200000)⟩, ⟨247, true, (166087/1000000)⟩, ⟨256, true, (64121/500000)⟩, ⟨129, true, (116711/1000000)⟩, ⟨356, true, (176167/1000000)⟩, ⟨189, true, (301121/1000000)⟩, ⟨248, true, (34951/100000)⟩, ⟨13, true, (87447/250000)⟩, ⟨25, true, (163181/500000)⟩, ⟨35, true, (714469/1000000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 25, 30, 33, 36, 39, 40, 43, 46, 49, 52, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [32, 54, 21, 56, 29, 82, 80], ⟨27, true, (140367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 55, 22, 57, 26, 64, 63], ⟨367, true, (102393/1000000)⟩⟩, ⟨.polynomial 47, [29, 53], ⟨48, true, (259297/1000000)⟩⟩, ⟨.polynomial 48, [33, 50], ⟨58, true, (450347/1000000)⟩⟩, ⟨.polynomial 49, [32, 51], ⟨18, true, (259567/1000000)⟩⟩, ⟨.polynomial 50, [31, 38], ⟨139, true, (24511/125000)⟩⟩, ⟨.polynomial 51, [4, 10], ⟨35, true, (89313/125000)⟩⟩, ⟨.polynomial 52, [18, 20], ⟨289, true, (356313/500000)⟩⟩]
def state48 : List Endpoint := [⟨289, true, (356313/500000)⟩, ⟨35, true, (89313/125000)⟩, ⟨139, true, (24511/125000)⟩, ⟨18, true, (259567/1000000)⟩, ⟨58, true, (450347/1000000)⟩, ⟨48, true, (259297/1000000)⟩, ⟨367, true, (102393/1000000)⟩, ⟨27, true, (140367/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [7, 84, 77], ⟨25, true, (326367/1000000)⟩⟩, ⟨.polynomial 55, [88, 16, 72], ⟨13, true, (8751/25000)⟩⟩, ⟨.polynomial 56, [87, 86, 19], ⟨45, true, (30109/100000)⟩⟩, ⟨.polynomial 57, [88, 14, 69], ⟨14, true, (339959/1000000)⟩⟩, ⟨.polynomial 58, [85, 23, 10], ⟨237, true, (147957/500000)⟩⟩, ⟨.polynomial 60, [83, 81, 19], ⟨248, true, (349749/1000000)⟩⟩, ⟨.polynomial 61, [36, 15, 71], ⟨249, true, (41657/100000)⟩⟩, ⟨.polynomial 62, [38, 83, 29], ⟨258, true, (420987/1000000)⟩⟩]
def state49 : List Endpoint := [⟨258, true, (420987/1000000)⟩, ⟨249, true, (41657/100000)⟩, ⟨248, true, (349749/1000000)⟩, ⟨237, true, (147957/500000)⟩, ⟨14, true, (339959/1000000)⟩, ⟨45, true, (30109/100000)⟩, ⟨13, true, (8751/25000)⟩, ⟨25, true, (326367/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 65, [74, 31, 70], ⟨148, true, (84607/250000)⟩⟩, ⟨.polynomial 67, [21, 17, 30], ⟨569, true, (334027/1000000)⟩⟩, ⟨.polynomial 68, [72, 28, 71], ⟨189, true, (75281/250000)⟩⟩, ⟨.polynomial 69, [12, 94, 9, 36, 65], ⟨15, true, (2747/20000)⟩⟩, ⟨.polynomial 2, [102, 12, 100, 44, 56], ⟨29, true, (29877/250000)⟩⟩, ⟨.polynomial 3, [91, 13, 6, 89, 62], ⟨269, true, (159891/1000000)⟩⟩, ⟨.polynomial 4, [15, 87, 100, 89, 72], ⟨358, true, (61147/500000)⟩⟩, ⟨.polynomial 7, [16, 86, 102, 87, 71], ⟨356, true, (44043/250000)⟩⟩]
def state50 : List Endpoint := [⟨356, true, (44043/250000)⟩, ⟨358, true, (61147/500000)⟩, ⟨269, true, (159891/1000000)⟩, ⟨29, true, (29877/250000)⟩, ⟨15, true, (2747/20000)⟩, ⟨189, true, (75281/250000)⟩, ⟨569, true, (334027/1000000)⟩, ⟨148, true, (84607/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [15, 91, 13, 43, 73], ⟨245, true, (182847/1000000)⟩⟩, ⟨.polynomial 8, [18, 94, 101, 44, 77], ⟨357, true, (39113/250000)⟩⟩, ⟨.polynomial 12, [12, 42, 18, 86, 64], ⟨489, true, (138719/1000000)⟩⟩, ⟨.polynomial 13, [6, 8, 102, 19, 71], ⟨129, true, (116731/1000000)⟩⟩, ⟨.polynomial 16, [99, 107, 40, 111, 98, 18, 78], ⟨126, true, (4417/31250)⟩⟩, ⟨.polynomial 72, [4, 103, 89, 110, 15, 37, 67], ⟨46, true, (185761/1000000)⟩⟩, ⟨.polynomial 19, [83, 49, 48, 99, 91, 14, 67], ⟨378, true, (70829/500000)⟩⟩, ⟨.polynomial 20, [98, 112, 20, 104, 24, 101, 81], ⟨256, true, (64123/500000)⟩⟩]
def state51 : List Endpoint := [⟨256, true, (64123/500000)⟩, ⟨378, true, (70829/500000)⟩, ⟨46, true, (185761/1000000)⟩, ⟨126, true, (4417/31250)⟩, ⟨129, true, (116731/1000000)⟩, ⟨489, true, (138719/1000000)⟩, ⟨357, true, (39113/250000)⟩, ⟨245, true, (182847/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 21, [52, 101, 99, 31, 21, 19, 81], ⟨247, true, (16617/100000)⟩⟩, ⟨.polynomial 73, [99, 101, 45, 105, 96, 19, 69], ⟨346, true, (28243/200000)⟩⟩, ⟨.polynomial 24, [15, 107, 26, 97, 6, 96, 70], ⟨369, true, (127123/1000000)⟩⟩, ⟨.polynomial 26, [21, 35, 8, 104, 27, 44, 75], ⟨578, true, (7879/50000)⟩⟩, ⟨.polynomial 79, [26, 41, 30, 110, 111, 98, 82], ⟨168, true, (186241/1000000)⟩⟩, ⟨.polynomial 28, [30, 47, 17, 98, 27, 37, 71], ⟨79, true, (39463/250000)⟩⟩, ⟨.polynomial 30, [117, 8, 4], ⟨34, true, (52497/125000)⟩⟩, ⟨.polynomial 75, [88, 118, 15], ⟨56, false, (151683/250000)⟩⟩]
def state52 : List Endpoint := [⟨56, false, (151683/250000)⟩, ⟨34, true, (52497/125000)⟩, ⟨79, true, (39463/250000)⟩, ⟨168, true, (186241/1000000)⟩, ⟨578, true, (7879/50000)⟩, ⟨369, true, (127123/1000000)⟩, ⟨346, true, (28243/200000)⟩, ⟨247, true, (16617/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨56, false, (151683/250000)⟩, ⟨34, true, (52497/125000)⟩, ⟨79, true, (39463/250000)⟩, ⟨168, true, (186241/1000000)⟩, ⟨578, true, (7879/50000)⟩, ⟨369, true, (127123/1000000)⟩, ⟨346, true, (28243/200000)⟩, ⟨247, true, (16617/100000)⟩, ⟨256, true, (64123/500000)⟩, ⟨378, true, (70829/500000)⟩, ⟨126, true, (4417/31250)⟩, ⟨129, true, (116731/1000000)⟩, ⟨357, true, (39113/250000)⟩, ⟨245, true, (182847/1000000)⟩, ⟨356, true, (44043/250000)⟩, ⟨358, true, (61147/500000)⟩, ⟨269, true, (159891/1000000)⟩, ⟨189, true, (75281/250000)⟩, ⟨569, true, (334027/1000000)⟩, ⟨148, true, (84607/250000)⟩, ⟨248, true, (349749/1000000)⟩, ⟨14, true, (339959/1000000)⟩, ⟨45, true, (30109/100000)⟩, ⟨13, true, (8751/25000)⟩, ⟨25, true, (326367/1000000)⟩, ⟨289, true, (356313/500000)⟩, ⟨35, true, (89313/125000)⟩, ⟨139, true, (24511/125000)⟩, ⟨18, true, (259567/1000000)⟩, ⟨58, true, (450347/1000000)⟩, ⟨48, true, (259297/1000000)⟩, ⟨27, true, (140367/1000000)⟩, ⟨579, true, (123511/1000000)⟩, ⟨127, true, (9541/50000)⟩, ⟨16, true, (4101/25000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 47, 49, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [79, 76, 6], ⟨234, true, (65443/200000)⟩⟩, ⟨.polynomial 33, [80, 9, 15], ⟨235, true, (198709/500000)⟩⟩, ⟨.polynomial 34, [81, 12, 71], ⟨123, true, (20459/62500)⟩⟩, ⟨.polynomial 35, [82, 19, 8], ⟨239, true, (190007/500000)⟩⟩, ⟨.polynomial 76, [14, 78, 7], ⟨128, true, (84117/200000)⟩⟩, ⟨.polynomial 40, [17, 72, 37], ⟨359, true, (372963/1000000)⟩⟩, ⟨.polynomial 41, [15, 73, 65], ⟨389, true, (163829/500000)⟩⟩, ⟨.polynomial 77, [69, 11, 67], ⟨158, true, (17179/50000)⟩⟩]
def state53 : List Endpoint := [⟨158, true, (17179/50000)⟩, ⟨389, true, (163829/500000)⟩, ⟨359, true, (372963/1000000)⟩, ⟨128, true, (84117/200000)⟩, ⟨239, true, (190007/500000)⟩, ⟨123, true, (20459/62500)⟩, ⟨235, true, (198709/500000)⟩, ⟨234, true, (65443/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 78, [26, 8], ⟨59, true, (67959/500000)⟩⟩, ⟨.polynomial 45, [3, 48], ⟨589, true, (27551/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [68, 85, 92, 41, 11, 9, 83], ⟨347, true, (194307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 86, 93, 42, 41, 31, 77], ⟨478, true, (38131/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 86, 92, 99, 34, 25, 78], ⟨456, true, (151039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 82, 47, 98, 42, 28, 5], ⟨568, true, (199773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 83, 48, 99, 16, 81, 50], ⟨679, true, (105267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 83, 95, 100, 36, 87, 34], ⟨146, true, (37611/100000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (37611/100000)⟩, ⟨679, true, (105267/1000000)⟩, ⟨568, true, (199773/1000000)⟩, ⟨456, true, (151039/1000000)⟩, ⟨478, true, (38131/250000)⟩, ⟨347, true, (194307/1000000)⟩, ⟨589, true, (27551/200000)⟩, ⟨59, true, (67959/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [69, 84, 96, 101, 97, 43, 33], ⟨169, true, (38417/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [68, 80, 19, 100, 104, 93, 33], ⟨267, true, (100529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 24, 94, 97, 42, 44, 40], ⟨56, true, (364847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 25, 95, 98, 107, 42, 40], ⟨16, true, (1313/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [68, 89, 30, 99, 40, 91, 39], ⟨468, true, (163827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [69, 90, 31, 100, 46, 14, 38], ⟨689, true, (7297/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [69, 1, 96, 98, 97, 57, 26], ⟨567, true, (13159/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 85, 56, 98, 99, 10, 7], ⟨467, true, (27667/200000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (27667/200000)⟩, ⟨567, true, (13159/125000)⟩, ⟨689, true, (7297/20000)⟩, ⟨468, true, (163827/1000000)⟩, ⟨16, true, (1313/8000)⟩, ⟨56, true, (364847/1000000)⟩, ⟨267, true, (100529/1000000)⟩, ⟨169, true, (38417/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 87, 91, 13, 93, 8, 7], ⟨167, true, (139393/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [64, 84, 92, 34, 48, 53, 106], ⟨17, true, (154063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [65, 85, 93, 35, 23, 21, 37], ⟨127, true, (47723/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [66, 86, 94, 36, 23, 52], ⟨279, true, (78753/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [65, 3, 4, 92, 93, 89, 46], ⟨579, true, (61763/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [67, 89, 33, 91, 53, 117, 115], ⟨27, true, (8773/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 90, 34, 92, 44, 99, 98], ⟨367, true, (51197/500000)⟩⟩, ⟨.polynomial 47, [51, 88], ⟨48, true, (129737/500000)⟩⟩]
def state56 : List Endpoint := [⟨48, true, (129737/500000)⟩, ⟨367, true, (51197/500000)⟩, ⟨27, true, (8773/62500)⟩, ⟨579, true, (61763/500000)⟩, ⟨279, true, (78753/500000)⟩, ⟨127, true, (47723/250000)⟩, ⟨17, true, (154063/1000000)⟩, ⟨167, true, (139393/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨48, true, (129737/500000)⟩, ⟨367, true, (51197/500000)⟩, ⟨27, true, (8773/62500)⟩, ⟨579, true, (61763/500000)⟩, ⟨279, true, (78753/500000)⟩, ⟨127, true, (47723/250000)⟩, ⟨17, true, (154063/1000000)⟩, ⟨567, true, (13159/125000)⟩, ⟨689, true, (7297/20000)⟩, ⟨468, true, (163827/1000000)⟩, ⟨16, true, (1313/8000)⟩, ⟨56, true, (364847/1000000)⟩, ⟨267, true, (100529/1000000)⟩, ⟨169, true, (38417/250000)⟩, ⟨146, true, (37611/100000)⟩, ⟨679, true, (105267/1000000)⟩, ⟨568, true, (199773/1000000)⟩, ⟨456, true, (151039/1000000)⟩, ⟨478, true, (38131/250000)⟩, ⟨589, true, (27551/200000)⟩, ⟨59, true, (67959/500000)⟩, ⟨389, true, (163829/500000)⟩, ⟨235, true, (198709/500000)⟩, ⟨34, true, (52497/125000)⟩, ⟨247, true, (16617/100000)⟩, ⟨256, true, (64123/500000)⟩, ⟨129, true, (116731/1000000)⟩, ⟨189, true, (75281/250000)⟩, ⟨45, true, (30109/100000)⟩, ⟨13, true, (8751/25000)⟩, ⟨35, true, (89313/125000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 30, 33, 39, 40, 43, 49, 54, 55, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 48, [30, 49], ⟨58, true, (450369/1000000)⟩⟩, ⟨.polynomial 49, [30, 50], ⟨18, true, (129877/500000)⟩⟩, ⟨.polynomial 50, [29, 37], ⟨139, true, (19609/100000)⟩⟩, ⟨.polynomial 51, [4, 10], ⟨35, true, (178629/250000)⟩⟩, ⟨.polynomial 52, [16, 19], ⟨289, true, (356323/500000)⟩⟩, ⟨.polynomial 53, [7, 83, 76], ⟨25, true, (10199/31250)⟩⟩, ⟨.polynomial 55, [87, 16, 71], ⟨13, true, (2801/8000)⟩⟩, ⟨.polynomial 57, [86, 13, 67], ⟨14, true, (340063/1000000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (340063/1000000)⟩, ⟨13, true, (2801/8000)⟩, ⟨25, true, (10199/31250)⟩, ⟨289, true, (356323/500000)⟩, ⟨35, true, (178629/250000)⟩, ⟨139, true, (19609/100000)⟩, ⟨18, true, (129877/500000)⟩, ⟨58, true, (450369/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 58, [83, 20, 9], ⟨237, true, (295923/1000000)⟩⟩, ⟨.polynomial 60, [81, 79, 18], ⟨248, true, (349827/1000000)⟩⟩, ⟨.polynomial 61, [34, 14, 69], ⟨249, true, (104169/250000)⟩⟩, ⟨.polynomial 62, [36, 81, 27], ⟨258, true, (421019/1000000)⟩⟩, ⟨.polynomial 65, [72, 30, 68], ⟨148, true, (84631/250000)⟩⟩, ⟨.polynomial 67, [20, 16, 28], ⟨569, true, (66813/200000)⟩⟩, ⟨.polynomial 69, [10, 91, 7, 34, 62], ⟨15, true, (137387/1000000)⟩⟩, ⟨.polynomial 2, [99, 10, 97, 41, 53], ⟨29, true, (119517/1000000)⟩⟩]
def state58 : List Endpoint := [⟨29, true, (119517/1000000)⟩, ⟨15, true, (137387/1000000)⟩, ⟨569, true, (66813/200000)⟩, ⟨148, true, (84631/250000)⟩, ⟨258, true, (421019/1000000)⟩, ⟨249, true, (104169/250000)⟩, ⟨248, true, (349827/1000000)⟩, ⟨237, true, (295923/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 3, [88, 11, 5, 86, 59], ⟨269, true, (159909/1000000)⟩⟩, ⟨.polynomial 4, [13, 84, 97, 86, 69], ⟨358, true, (24459/200000)⟩⟩, ⟨.polynomial 7, [14, 83, 99, 84, 68], ⟨356, true, (176173/1000000)⟩⟩, ⟨.polynomial 71, [13, 88, 47, 41, 70], ⟨245, true, (3657/20000)⟩⟩, ⟨.polynomial 8, [16, 91, 98, 42, 74], ⟨357, true, (31291/200000)⟩⟩, ⟨.polynomial 12, [11, 40, 16, 83, 61], ⟨489, true, (27749/200000)⟩⟩, ⟨.polynomial 13, [6, 49, 99, 17, 68], ⟨129, true, (1824/15625)⟩⟩, ⟨.polynomial 16, [96, 104, 37, 108, 95, 16, 75], ⟨126, true, (141383/1000000)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (141383/1000000)⟩, ⟨129, true, (1824/15625)⟩, ⟨489, true, (27749/200000)⟩, ⟨357, true, (31291/200000)⟩, ⟨245, true, (3657/20000)⟩, ⟨356, true, (176173/1000000)⟩, ⟨358, true, (24459/200000)⟩, ⟨269, true, (159909/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 72, [4, 100, 86, 107, 14, 35, 64], ⟨46, true, (929/5000)⟩⟩, ⟨.polynomial 19, [80, 47, 46, 96, 88, 13, 64], ⟨378, true, (141667/1000000)⟩⟩, ⟨.polynomial 20, [95, 109, 54, 101, 22, 98, 78], ⟨256, true, (16031/125000)⟩⟩, ⟨.polynomial 21, [50, 98, 96, 29, 55, 18, 78], ⟨247, true, (166201/1000000)⟩⟩, ⟨.polynomial 73, [96, 98, 42, 102, 93, 18, 66], ⟨346, true, (141253/1000000)⟩⟩, ⟨.polynomial 24, [56, 104, 24, 94, 6, 93, 67], ⟨369, true, (63563/500000)⟩⟩, ⟨.polynomial 26, [20, 33, 8, 101, 25, 61, 72], ⟨578, true, (157603/1000000)⟩⟩, ⟨.polynomial 79, [24, 39, 28, 107, 108, 95, 79], ⟨168, true, (11643/62500)⟩⟩]
def state60 : List Endpoint := [⟨168, true, (11643/62500)⟩, ⟨578, true, (157603/1000000)⟩, ⟨369, true, (63563/500000)⟩, ⟨346, true, (141253/1000000)⟩, ⟨247, true, (166201/1000000)⟩, ⟨256, true, (16031/125000)⟩, ⟨378, true, (141667/1000000)⟩, ⟨46, true, (929/5000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 28, [28, 64, 17, 95, 25, 35, 68], ⟨79, true, (39469/250000)⟩⟩, ⟨.polynomial 30, [114, 8, 4], ⟨34, true, (420053/1000000)⟩⟩, ⟨.polynomial 75, [85, 115, 15], ⟨56, false, (606731/1000000)⟩⟩, ⟨.polynomial 32, [110, 107, 6], ⟨234, true, (327253/1000000)⟩⟩, ⟨.polynomial 33, [111, 9, 17], ⟨235, true, (397421/1000000)⟩⟩, ⟨.polynomial 34, [112, 13, 102], ⟨123, true, (327383/1000000)⟩⟩, ⟨.polynomial 35, [113, 21, 8], ⟨239, true, (76007/200000)⟩⟩, ⟨.polynomial 76, [15, 109, 7], ⟨128, true, (420671/1000000)⟩⟩]
def state61 : List Endpoint := [⟨128, true, (420671/1000000)⟩, ⟨239, true, (76007/200000)⟩, ⟨123, true, (327383/1000000)⟩, ⟨235, true, (397421/1000000)⟩, ⟨234, true, (327253/1000000)⟩, ⟨56, false, (606731/1000000)⟩, ⟨34, true, (420053/1000000)⟩, ⟨79, true, (39469/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨128, true, (420671/1000000)⟩, ⟨239, true, (76007/200000)⟩, ⟨123, true, (327383/1000000)⟩, ⟨235, true, (397421/1000000)⟩, ⟨234, true, (327253/1000000)⟩, ⟨56, false, (606731/1000000)⟩, ⟨34, true, (420053/1000000)⟩, ⟨79, true, (39469/250000)⟩, ⟨578, true, (157603/1000000)⟩, ⟨346, true, (141253/1000000)⟩, ⟨247, true, (166201/1000000)⟩, ⟨256, true, (16031/125000)⟩, ⟨378, true, (141667/1000000)⟩, ⟨126, true, (141383/1000000)⟩, ⟨129, true, (1824/15625)⟩, ⟨357, true, (31291/200000)⟩, ⟨358, true, (24459/200000)⟩, ⟨269, true, (159909/1000000)⟩, ⟨569, true, (66813/200000)⟩, ⟨148, true, (84631/250000)⟩, ⟨248, true, (349827/1000000)⟩, ⟨14, true, (340063/1000000)⟩, ⟨13, true, (2801/8000)⟩, ⟨25, true, (10199/31250)⟩, ⟨289, true, (356323/500000)⟩, ⟨35, true, (178629/250000)⟩, ⟨139, true, (19609/100000)⟩, ⟨18, true, (129877/500000)⟩, ⟨58, true, (450369/1000000)⟩, ⟨48, true, (129737/500000)⟩, ⟨367, true, (51197/500000)⟩, ⟨27, true, (8773/62500)⟩, ⟨579, true, (61763/500000)⟩, ⟨127, true, (47723/250000)⟩, ⟨16, true, (1313/8000)⟩, ⟨169, true, (38417/250000)⟩, ⟨456, true, (151039/1000000)⟩, ⟨189, true, (75281/250000)⟩, ⟨45, true, (30109/100000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17, 19, 22, 23, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 50, 53, 57, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 40, [15, 71, 32], ⟨359, true, (372981/1000000)⟩⟩, ⟨.polynomial 41, [13, 72, 64], ⟨389, true, (327667/1000000)⟩⟩, ⟨.polynomial 77, [68, 10, 66], ⟨158, true, (343603/1000000)⟩⟩, ⟨.polynomial 78, [21, 8], ⟨59, true, (67967/500000)⟩⟩, ⟨.polynomial 45, [3, 47], ⟨589, true, (137761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 84, 91, 36, 11, 9, 82], ⟨347, true, (48581/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 85, 92, 37, 35, 26, 76], ⟨478, true, (1907/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 80, 41, 96, 35, 23, 4], ⟨568, true, (9989/50000)⟩⟩]
def state62 : List Endpoint := [⟨568, true, (9989/50000)⟩, ⟨478, true, (1907/12500)⟩, ⟨347, true, (48581/250000)⟩, ⟨589, true, (137761/1000000)⟩, ⟨59, true, (67967/500000)⟩, ⟨158, true, (343603/1000000)⟩, ⟨389, true, (327667/1000000)⟩, ⟨359, true, (372981/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 81, 42, 97, 15, 79, 48], ⟨679, true, (10527/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 81, 93, 98, 30, 85, 28], ⟨146, true, (376189/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 77, 17, 97, 101, 90, 27], ⟨267, true, (100531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 20, 91, 94, 34, 36, 49], ⟨56, true, (364851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 21, 92, 95, 104, 34, 33], ⟨16, true, (164151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [65, 86, 26, 96, 33, 88, 32], ⟨468, true, (40963/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 87, 27, 97, 38, 12, 51], ⟨689, true, (364857/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 1, 93, 95, 94, 54, 23], ⟨567, true, (4211/40000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (4211/40000)⟩, ⟨689, true, (364857/1000000)⟩, ⟨468, true, (40963/250000)⟩, ⟨16, true, (164151/1000000)⟩, ⟨56, true, (364851/1000000)⟩, ⟨267, true, (100531/1000000)⟩, ⟨146, true, (376189/1000000)⟩, ⟨679, true, (10527/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 82, 49, 95, 96, 52, 6], ⟨467, true, (138349/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 84, 88, 11, 90, 7, 52], ⟨167, true, (139403/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [61, 81, 89, 30, 40, 45, 103], ⟨17, true, (154103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [62, 82, 90, 31, 21, 19, 33], ⟨127, true, (95457/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 83, 91, 32, 21, 44], ⟨279, true, (19689/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [62, 3, 4, 89, 90, 86, 39], ⟨579, true, (123531/1000000)⟩⟩, ⟨.polynomial 47, [42, 83], ⟨48, true, (64883/250000)⟩⟩, ⟨.polynomial 49, [45, 80], ⟨18, true, (259817/1000000)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (259817/1000000)⟩, ⟨48, true, (64883/250000)⟩, ⟨579, true, (123531/1000000)⟩, ⟨279, true, (19689/125000)⟩, ⟨127, true, (95457/500000)⟩, ⟨17, true, (154103/1000000)⟩, ⟨167, true, (139403/1000000)⟩, ⟨467, true, (138349/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨18, true, (259817/1000000)⟩, ⟨48, true, (64883/250000)⟩, ⟨579, true, (123531/1000000)⟩, ⟨279, true, (19689/125000)⟩, ⟨127, true, (95457/500000)⟩, ⟨17, true, (154103/1000000)⟩, ⟨567, true, (4211/40000)⟩, ⟨689, true, (364857/1000000)⟩, ⟨468, true, (40963/250000)⟩, ⟨16, true, (164151/1000000)⟩, ⟨56, true, (364851/1000000)⟩, ⟨267, true, (100531/1000000)⟩, ⟨146, true, (376189/1000000)⟩, ⟨679, true, (10527/100000)⟩, ⟨568, true, (9989/50000)⟩, ⟨478, true, (1907/12500)⟩, ⟨589, true, (137761/1000000)⟩, ⟨59, true, (67967/500000)⟩, ⟨389, true, (327667/1000000)⟩, ⟨235, true, (397421/1000000)⟩, ⟨247, true, (166201/1000000)⟩, ⟨256, true, (16031/125000)⟩, ⟨129, true, (1824/15625)⟩, ⟨25, true, (10199/31250)⟩, ⟨139, true, (19609/100000)⟩, ⟨367, true, (51197/500000)⟩, ⟨27, true, (8773/62500)⟩, ⟨169, true, (38417/250000)⟩, ⟨189, true, (75281/250000)⟩, ⟨45, true, (30109/100000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨89, false, (87603545121/100000000000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 27, 34, 35, 38, 47, 50, 54, 55, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [25, 6], ⟨35, true, (714519/1000000)⟩⟩, ⟨.polynomial 52, [12, 14], ⟨289, true, (712651/1000000)⟩⟩, ⟨.polynomial 55, [82, 11, 66], ⟨13, true, (350151/1000000)⟩⟩, ⟨.polynomial 57, [81, 8, 62], ⟨14, true, (340103/1000000)⟩⟩, ⟨.polynomial 60, [75, 73, 12], ⟨248, true, (87463/250000)⟩⟩, ⟨.polynomial 61, [25, 8, 63], ⟨249, true, (416713/1000000)⟩⟩, ⟨.polynomial 62, [27, 75, 20], ⟨258, true, (105257/250000)⟩⟩, ⟨.polynomial 65, [66, 22, 62], ⟨148, true, (1058/3125)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (1058/3125)⟩, ⟨258, true, (105257/250000)⟩, ⟨249, true, (416713/1000000)⟩, ⟨248, true, (87463/250000)⟩, ⟨14, true, (340103/1000000)⟩, ⟨13, true, (350151/1000000)⟩, ⟨289, true, (712651/1000000)⟩, ⟨35, true, (714519/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 67, [14, 10, 21], ⟨569, true, (83519/250000)⟩⟩, ⟨.polynomial 69, [8, 85, 6, 26, 56], ⟨15, true, (68699/500000)⟩⟩, ⟨.polynomial 2, [93, 8, 91, 32, 47], ⟨29, true, (119519/1000000)⟩⟩, ⟨.polynomial 3, [82, 9, 5, 80, 53], ⟨269, true, (31983/200000)⟩⟩, ⟨.polynomial 7, [11, 76, 92, 77, 61], ⟨356, true, (88087/500000)⟩⟩, ⟨.polynomial 71, [36, 81, 42, 32, 63], ⟨245, true, (182851/1000000)⟩⟩, ⟨.polynomial 8, [13, 84, 91, 33, 67], ⟨357, true, (19557/125000)⟩⟩, ⟨.polynomial 12, [10, 31, 13, 76, 54], ⟨489, true, (138753/1000000)⟩⟩]
def state66 : List Endpoint := [⟨489, true, (138753/1000000)⟩, ⟨357, true, (19557/125000)⟩, ⟨245, true, (182851/1000000)⟩, ⟨356, true, (88087/500000)⟩, ⟨269, true, (31983/200000)⟩, ⟨29, true, (119519/1000000)⟩, ⟨15, true, (68699/500000)⟩, ⟨569, true, (83519/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 13, [5, 44, 92, 14, 61], ⟨129, true, (116737/1000000)⟩⟩, ⟨.polynomial 16, [89, 97, 29, 101, 88, 14, 68], ⟨126, true, (28279/200000)⟩⟩, ⟨.polynomial 72, [4, 93, 79, 100, 13, 28, 57], ⟨46, true, (185813/1000000)⟩⟩, ⟨.polynomial 19, [73, 38, 37, 89, 81, 12, 57], ⟨378, true, (141669/1000000)⟩⟩, ⟨.polynomial 73, [87, 89, 32, 93, 84, 15, 57], ⟨346, true, (28253/200000)⟩⟩, ⟨.polynomial 24, [49, 95, 19, 85, 4, 84, 58], ⟨369, true, (127127/1000000)⟩⟩, ⟨.polynomial 26, [17, 24, 6, 92, 20, 52, 63], ⟨578, true, (15761/100000)⟩⟩, ⟨.polynomial 79, [20, 30, 47, 98, 99, 86, 70], ⟨168, true, (93151/500000)⟩⟩]
def state67 : List Endpoint := [⟨168, true, (93151/500000)⟩, ⟨578, true, (15761/100000)⟩, ⟨369, true, (127127/1000000)⟩, ⟨346, true, (28253/200000)⟩, ⟨378, true, (141669/1000000)⟩, ⟨46, true, (185813/1000000)⟩, ⟨126, true, (28279/200000)⟩, ⟨129, true, (116737/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [23, 55, 14, 86, 21, 26, 59], ⟨79, true, (157883/1000000)⟩⟩, ⟨.polynomial 30, [105, 6, 4], ⟨34, true, (210039/500000)⟩⟩, ⟨.polynomial 75, [76, 106, 13], ⟨56, false, (60673/100000)⟩⟩, ⟨.polynomial 32, [101, 98, 6], ⟨234, true, (65453/200000)⟩⟩, ⟨.polynomial 34, [102, 10, 92], ⟨123, true, (65479/200000)⟩⟩, ⟨.polynomial 35, [103, 17, 7], ⟨239, true, (190021/500000)⟩⟩, ⟨.polynomial 76, [12, 99, 6], ⟨128, true, (420697/1000000)⟩⟩, ⟨.polynomial 40, [16, 93, 33], ⟨359, true, (372987/1000000)⟩⟩]
def state68 : List Endpoint := [⟨359, true, (372987/1000000)⟩, ⟨128, true, (420697/1000000)⟩, ⟨239, true, (190021/500000)⟩, ⟨123, true, (65479/200000)⟩, ⟨234, true, (65453/200000)⟩, ⟨56, false, (60673/100000)⟩, ⟨34, true, (210039/500000)⟩, ⟨79, true, (157883/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨359, true, (372987/1000000)⟩, ⟨128, true, (420697/1000000)⟩, ⟨239, true, (190021/500000)⟩, ⟨123, true, (65479/200000)⟩, ⟨234, true, (65453/200000)⟩, ⟨56, false, (60673/100000)⟩, ⟨34, true, (210039/500000)⟩, ⟨79, true, (157883/1000000)⟩, ⟨578, true, (15761/100000)⟩, ⟨346, true, (28253/200000)⟩, ⟨378, true, (141669/1000000)⟩, ⟨126, true, (28279/200000)⟩, ⟨129, true, (116737/1000000)⟩, ⟨245, true, (182851/1000000)⟩, ⟨269, true, (31983/200000)⟩, ⟨569, true, (83519/250000)⟩, ⟨148, true, (1058/3125)⟩, ⟨248, true, (87463/250000)⟩, ⟨14, true, (340103/1000000)⟩, ⟨13, true, (350151/1000000)⟩, ⟨289, true, (712651/1000000)⟩, ⟨35, true, (714519/1000000)⟩, ⟨18, true, (259817/1000000)⟩, ⟨48, true, (64883/250000)⟩, ⟨127, true, (95457/500000)⟩, ⟨16, true, (164151/1000000)⟩, ⟨25, true, (10199/31250)⟩, ⟨367, true, (51197/500000)⟩, ⟨27, true, (8773/62500)⟩, ⟨169, true, (38417/250000)⟩, ⟨45, true, (30109/100000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨389, false, (32257576579/50000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨49, false, (41308597453/50000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 18, 20, 23, 24, 27, 28, 29, 30, 31, 32, 33, 36, 41, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 45, [0, 35], ⟨589, true, (137763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [52, 68, 75, 29, 7, 5, 66], ⟨347, true, (194329/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 69, 76, 30, 25, 19, 61], ⟨478, true, (38143/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 69, 75, 82, 33, 16, 62], ⟨456, true, (472/3125)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 66, 29, 81, 11, 64, 36], ⟨679, true, (105271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 66, 77, 82, 23, 69, 21], ⟨146, true, (376219/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [51, 62, 13, 81, 85, 74, 20], ⟨267, true, (25133/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 16, 75, 78, 33, 28, 37], ⟨56, true, (91213/250000)⟩⟩]
def state69 : List Endpoint := [⟨56, true, (91213/250000)⟩, ⟨267, true, (25133/250000)⟩, ⟨146, true, (376219/1000000)⟩, ⟨679, true, (105271/1000000)⟩, ⟨456, true, (472/3125)⟩, ⟨478, true, (38143/250000)⟩, ⟨347, true, (194329/1000000)⟩, ⟨589, true, (137763/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 17, 76, 79, 88, 27, 26], ⟨16, true, (513/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [52, 71, 20, 80, 26, 72, 25], ⟨468, true, (163861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [52, 0, 76, 78, 77, 41, 18], ⟨567, true, (26319/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 66, 35, 78, 79, 7, 5], ⟨467, true, (69177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 68, 72, 10, 74, 6, 41], ⟨167, true, (139407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [48, 65, 73, 23, 32, 35, 86], ⟨17, true, (30823/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [49, 66, 74, 24, 17, 15, 26], ⟨127, true, (4773/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [50, 67, 75, 25, 17, 35], ⟨279, true, (78757/500000)⟩⟩]
def state70 : List Endpoint := [⟨279, true, (78757/500000)⟩, ⟨127, true, (4773/25000)⟩, ⟨17, true, (30823/200000)⟩, ⟨167, true, (139407/1000000)⟩, ⟨467, true, (69177/500000)⟩, ⟨567, true, (26319/250000)⟩, ⟨468, true, (163861/1000000)⟩, ⟨16, true, (513/3125)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [49, 3, 4, 73, 74, 70, 31], ⟨579, true, (30883/250000)⟩⟩, ⟨.polynomial 51, [44, 6], ⟨35, true, (17863/25000)⟩⟩, ⟨.polynomial 52, [11, 13], ⟨289, true, (712653/1000000)⟩⟩, ⟨.polynomial 55, [96, 10, 81], ⟨13, true, (4377/12500)⟩⟩, ⟨.polynomial 57, [95, 6, 77], ⟨14, true, (68023/200000)⟩⟩, ⟨.polynomial 60, [89, 87, 11], ⟨248, true, (349861/1000000)⟩⟩, ⟨.polynomial 65, [79, 19, 75], ⟨148, true, (84643/250000)⟩⟩, ⟨.polynomial 67, [12, 6, 18], ⟨569, true, (334079/1000000)⟩⟩]
def state71 : List Endpoint := [⟨569, true, (334079/1000000)⟩, ⟨148, true, (84643/250000)⟩, ⟨248, true, (349861/1000000)⟩, ⟨14, true, (68023/200000)⟩, ⟨13, true, (4377/12500)⟩, ⟨289, true, (712653/1000000)⟩, ⟨35, true, (17863/25000)⟩, ⟨579, true, (30883/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨569, true, (334079/1000000)⟩, ⟨148, true, (84643/250000)⟩, ⟨248, true, (349861/1000000)⟩, ⟨14, true, (68023/200000)⟩, ⟨13, true, (4377/12500)⟩, ⟨289, true, (712653/1000000)⟩, ⟨35, true, (17863/25000)⟩, ⟨579, true, (30883/250000)⟩, ⟨279, true, (78757/500000)⟩, ⟨127, true, (4773/25000)⟩, ⟨567, true, (26319/250000)⟩, ⟨56, true, (91213/250000)⟩, ⟨146, true, (376219/1000000)⟩, ⟨679, true, (105271/1000000)⟩, ⟨456, true, (472/3125)⟩, ⟨589, true, (137763/1000000)⟩, ⟨56, false, (60673/100000)⟩, ⟨245, true, (182851/1000000)⟩, ⟨27, true, (8773/62500)⟩, ⟨169, true, (38417/250000)⟩, ⟨457, true, (11509/100000)⟩, ⟨179, true, (28781/250000)⟩, ⟨146, false, (73429/100000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 16, 18, 19, 20, 23, 29, 37, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 12, [2, 15, 5, 43, 27], ⟨489, true, (27751/200000)⟩⟩, ⟨.polynomial 16, [54, 61, 13, 65, 53, 5, 36], ⟨126, true, (141399/1000000)⟩⟩, ⟨.polynomial 72, [19, 58, 45, 64, 4, 13, 29], ⟨46, true, (92909/500000)⟩⟩, ⟨.polynomial 73, [51, 53, 15, 57, 49, 5, 29], ⟨346, true, (141269/1000000)⟩⟩, ⟨.polynomial 26, [6, 11, 3, 55, 9, 24, 33], ⟨578, true, (39403/250000)⟩⟩, ⟨.polynomial 30, [65, 2, 1], ⟨34, true, (420087/1000000)⟩⟩, ⟨.polynomial 32, [61, 58, 2], ⟨234, true, (327269/1000000)⟩⟩, ⟨.polynomial 78, [7, 23], ⟨59, true, (6797/50000)⟩⟩]
def state72 : List Endpoint := [⟨59, true, (6797/50000)⟩, ⟨234, true, (327269/1000000)⟩, ⟨34, true, (420087/1000000)⟩, ⟨578, true, (39403/250000)⟩, ⟨346, true, (141269/1000000)⟩, ⟨46, true, (92909/500000)⟩, ⟨126, true, (141399/1000000)⟩, ⟨489, true, (27751/200000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [44, 59, 66, 26, 2, 1, 57], ⟨347, true, (194331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [42, 54, 65, 69, 12, 57, 10], ⟨146, true, (94057/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [41, 6, 62, 65, 73, 14, 13], ⟨16, true, (164163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [41, 57, 9, 66, 13, 58, 12], ⟨468, true, (163863/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 51, 21, 63, 64, 26, 2], ⟨467, true, (27671/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 53, 57, 4, 59, 3, 32], ⟨167, true, (8713/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 0, 1, 55, 56, 52, 14], ⟨579, true, (123533/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 52, 10, 54, 21, 19, 74], ⟨37, true, (170907/500000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (170907/500000)⟩, ⟨579, true, (123533/1000000)⟩, ⟨167, true, (8713/62500)⟩, ⟨467, true, (27671/200000)⟩, ⟨468, true, (163863/1000000)⟩, ⟨16, true, (164163/1000000)⟩, ⟨146, true, (94057/250000)⟩, ⟨347, true, (194331/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨37, true, (170907/500000)⟩, ⟨579, true, (123533/1000000)⟩, ⟨468, true, (163863/1000000)⟩, ⟨16, true, (164163/1000000)⟩, ⟨59, true, (6797/50000)⟩, ⟨289, true, (712653/1000000)⟩, ⟨35, true, (17863/25000)⟩, ⟨279, true, (78757/500000)⟩, ⟨567, true, (26319/250000)⟩, ⟨679, true, (105271/1000000)⟩, ⟨179, true, (28781/250000)⟩, ⟨135, false, (13686/15625)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 4, 5, 8, 21, 22, 24, 26, 29, 37, 40, 48, 50, 54, 57, 60, 62, 63, 66, 67, 68, 71, 72, 73, 75, 76, 77, 79] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 55, [26, 3, 17], ⟨13, true, (350163/1000000)⟩⟩, ⟨.polynomial 60, [22, 20, 3], ⟨248, true, (349863/1000000)⟩⟩, ⟨.polynomial 80, [22, 9, 3], ⟨259, true, (374047/1000000)⟩⟩, ⟨.polynomial 67, [11, 4, 12], ⟨569, true, (1044/3125)⟩⟩, ⟨.polynomial 69, [10, 28, 3, 8, 16], ⟨15, true, (137403/1000000)⟩⟩, ⟨.polynomial 28, [11, 15, 0, 21, 4, 6, 16], ⟨79, true, (78943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [19, 23, 9, 32, 0, 22, 16], ⟨679, true, (13159/125000)⟩⟩]
def state74 : List Endpoint := [⟨679, true, (13159/125000)⟩, ⟨79, true, (78943/500000)⟩, ⟨15, true, (137403/1000000)⟩, ⟨569, true, (1044/3125)⟩, ⟨259, true, (374047/1000000)⟩, ⟨248, true, (349863/1000000)⟩, ⟨13, true, (350163/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-17863/25000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-350163/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-712653/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-374047/1000000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-1044/3125),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-78757/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-13159/125000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-170907/500000),[])]
def factor11 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor12 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-349863/1000000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (17863/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((17863/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (350163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((350163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (712653/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((712653/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (374047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((374047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (1044/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((1044/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (78757/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((78757/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (13159/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((13159/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨37, true, (170907/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((170907/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (349863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((349863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((126171/1000000),(476393/1000000)), ((6199/50000),(6811/15625)), ((283897/500000),(875539/1000000)), ((53079/100000),(875539/1000000)), ((530691/1000000),(875539/1000000)), ((53079/100000),(438129/500000)), ((5531/15625),(64577/100000)), ((61871/500000),(191673/500000)), ((57339/200000),(137451/200000)), ((417537/1000000),(195773/250000)), ((836633/1000000),1), ((128417/1000000),(476259/1000000)), ((6199/50000),(494379/1000000)), ((101689/125000),1)]

def box0 : Box := [((123601/1000000),(238313/500000)), ((12353/100000),(109149/250000)), ((141759/250000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(384227/1000000)), ((70261/250000),(173437/250000)), ((206113/500000),(195819/250000)), ((836183/1000000),1), ((7909/62500),(119183/250000)), ((12353/100000),(123677/250000)), ((406547/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(141759/250000)⟩, ⟨1,0,false,(238313/500000)⟩, ⟨2,1,false,(109149/250000)⟩, ⟨2,10,true,(836183/1000000)⟩, ⟨2,13,true,(406547/500000)⟩, ⟨3,12,false,(501857/1000000)⟩, ⟨4,12,false,(123677/250000)⟩, ⟨5,8,true,(70261/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31443/250000),(238313/500000)), ((15487/125000),(109149/250000)), ((141759/250000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(76739/200000)), ((5723/20000),(85961/125000)), ((416801/1000000),(391629/500000)), ((836183/1000000),1), ((128101/1000000),(119183/250000)), ((12353/100000),(123677/250000)), ((406547/500000),1)]
def cutGroup1 : List Cut := [⟨6,8,true,(5723/20000)⟩, ⟨7,9,false,(391629/500000)⟩, ⟨8,7,false,(76739/200000)⟩, ⟨9,8,false,(85961/125000)⟩, ⟨10,9,true,(416801/1000000)⟩, ⟨11,0,true,(31443/250000)⟩, ⟨12,1,true,(15487/125000)⟩, ⟨13,11,true,(128101/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31443/250000),(238313/500000)), ((15487/125000),(436163/1000000)), ((11351/20000),(218909/250000)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(219083/250000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(76739/200000)), ((5723/20000),(85961/125000)), ((416801/1000000),(391629/500000)), ((836549/1000000),1), ((128101/1000000),(95313/200000)), ((15487/125000),(123677/250000)), ((406717/500000),1)]
def cutGroup2 : List Cut := [⟨0,2,true,(11351/20000)⟩, ⟨14,12,true,(15487/125000)⟩, ⟨15,11,false,(95313/200000)⟩, ⟨2,1,false,(436163/1000000)⟩, ⟨2,10,true,(836549/1000000)⟩, ⟨2,13,true,(406717/500000)⟩, ⟨16,2,false,(218909/250000)⟩, ⟨17,5,false,(219083/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31443/250000),(238313/500000)), ((15487/125000),(436163/1000000)), ((11351/20000),(218909/250000)), ((530199/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(219083/250000)), ((88453/250000),(645899/1000000)), ((1933/15625),(76721/200000)), ((143283/500000),(687573/1000000)), ((416801/1000000),(78321/100000)), ((836549/1000000),1), ((128101/1000000),(95313/200000)), ((15487/125000),(24733/50000)), ((406717/500000),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(1933/15625)⟩, ⟨4,12,false,(24733/50000)⟩, ⟨19,6,false,(645899/1000000)⟩, ⟨6,8,true,(143283/500000)⟩, ⟨7,9,false,(78321/100000)⟩, ⟨8,7,false,(76721/200000)⟩, ⟨20,6,true,(88453/250000)⟩, ⟨9,8,false,(687573/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31443/250000),(238313/500000)), ((61957/500000),(436163/1000000)), ((11351/20000),(218909/250000)), ((530691/1000000),(218909/250000)), ((530199/1000000),(218909/250000)), ((66321/125000),(13692/15625)), ((88453/250000),(645899/1000000)), ((1933/15625),(76721/200000)), ((143283/500000),(687573/1000000)), ((417373/1000000),(78321/100000)), ((836549/1000000),1), ((128101/1000000),(95313/200000)), ((61957/500000),(24733/50000)), ((406717/500000),1)]
def cutGroup4 : List Cut := [⟨10,9,true,(417373/1000000)⟩, ⟨21,4,false,(218909/250000)⟩, ⟨22,5,false,(13692/15625)⟩, ⟨23,12,true,(61957/500000)⟩, ⟨24,1,true,(61957/500000)⟩, ⟨25,3,false,(218909/250000)⟩, ⟨26,5,true,(66321/125000)⟩, ⟨27,3,true,(530691/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126171/1000000),(476393/1000000)), ((6199/50000),(436163/1000000)), ((283897/500000),(218909/250000)), ((530691/1000000),(218909/250000)), ((530199/1000000),(218909/250000)), ((530691/1000000),(13692/15625)), ((88453/250000),(645899/1000000)), ((1933/15625),(76721/200000)), ((143283/500000),(687573/1000000)), ((417373/1000000),(78321/100000)), ((836549/1000000),1), ((128417/1000000),(476259/1000000)), ((6199/50000),(24733/50000)), ((406717/500000),1)]
def cutGroup5 : List Cut := [⟨28,5,true,(530691/1000000)⟩, ⟨11,0,true,(126171/1000000)⟩, ⟨12,1,true,(6199/50000)⟩, ⟨13,11,true,(128417/1000000)⟩, ⟨0,2,true,(283897/500000)⟩, ⟨1,0,false,(476393/1000000)⟩, ⟨14,12,true,(6199/50000)⟩, ⟨15,11,false,(476259/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126171/1000000),(476393/1000000)), ((6199/50000),(6811/15625)), ((283897/500000),(875539/1000000)), ((530691/1000000),(218909/250000)), ((530199/1000000),(218909/250000)), ((530691/1000000),(438137/500000)), ((88453/250000),(64577/100000)), ((61871/500000),(76721/200000)), ((143283/500000),(687573/1000000)), ((417373/1000000),(78321/100000)), ((836633/1000000),1), ((128417/1000000),(476259/1000000)), ((6199/50000),(494379/1000000)), ((101689/125000),1)]
def cutGroup6 : List Cut := [⟨2,1,false,(6811/15625)⟩, ⟨2,10,true,(836633/1000000)⟩, ⟨2,13,true,(101689/125000)⟩, ⟨16,2,false,(875539/1000000)⟩, ⟨17,5,false,(438137/500000)⟩, ⟨18,7,true,(61871/500000)⟩, ⟨4,12,false,(494379/1000000)⟩, ⟨19,6,false,(64577/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126171/1000000),(476393/1000000)), ((6199/50000),(6811/15625)), ((283897/500000),(875539/1000000)), ((530691/1000000),(218909/250000)), ((530199/1000000),(875539/1000000)), ((530691/1000000),(438129/500000)), ((5531/15625),(64577/100000)), ((61871/500000),(191673/500000)), ((57339/200000),(137451/200000)), ((417537/1000000),(195773/250000)), ((836633/1000000),1), ((128417/1000000),(476259/1000000)), ((6199/50000),(494379/1000000)), ((101689/125000),1)]
def cutGroup7 : List Cut := [⟨6,8,true,(57339/200000)⟩, ⟨7,9,false,(195773/250000)⟩, ⟨8,7,false,(191673/500000)⟩, ⟨20,6,true,(5531/15625)⟩, ⟨9,8,false,(137451/200000)⟩, ⟨10,9,true,(417537/1000000)⟩, ⟨21,4,false,(875539/1000000)⟩, ⟨22,5,false,(438129/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨25,3,false,(875539/1000000)⟩, ⟨25,4,true,(530691/1000000)⟩, ⟨27,3,true,(53079/100000)⟩, ⟨28,5,true,(53079/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-85048767751/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-116165797219/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5881758287/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-25630234263/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7323551859/250000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-36861/250000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-10918712299/62500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-86247752081/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((17524313369/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((12729157413/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨158, false, (821503254047/1000000000000)⟩, ⟨148, false, (747239460873/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨139, false, (1683057709/2500000000)⟩, ⟨359, false, (751559/1000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨124, false, (43808442919/50000000000)⟩, ⟨237, false, (147134960107/250000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨235, false, (751559/1000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨18, false, (750087/1000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (63160501999/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (388354012179/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨245, true, (35835682347/200000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (16982339213/40000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (177955620243/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (821503254047/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((821503254047/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (747239460873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((747239460873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (321788205913/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((321788205913/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1683057709/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1683057709/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (751559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((751559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875539/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875539/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (410391232873/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((410391232873/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (41333306199/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((41333306199/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (751559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((751559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (823791393513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((823791393513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82113768583/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82113768583/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43801/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43801/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (16362345361/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((16362345361/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43808442919/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43808442919/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (147134960107/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((147134960107/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329279793111/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329279793111/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (751559/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((751559/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (658019215301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((658019215301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (21838763523/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((21838763523/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (750087/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((750087/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436318534007/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436318534007/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (41183216819/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((41183216819/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (20686191541/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((20686191541/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (119079228901/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((119079228901/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (656730421893/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((656730421893/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875539/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875539/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (412930444847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((412930444847/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (11909409667/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((11909409667/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (129068607311/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((129068607311/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (63160501999/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-63160501999/200000000000))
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267641099713/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267641099713/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53079/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53079/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124461/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124461/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (388354012179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-388354012179/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (53079/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-53079/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (35835682347/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-35835682347/200000000000))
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
    floor_seed hs (0,5,8) false (16982339213/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-16982339213/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (177955620243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-177955620243/500000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (1,[248, 269]), (-1,[249, 268])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 73, 68], ⟨357, false, (503539/1000000)⟩⟩, ⟨.polynomial 1, [81, 57, 79, 59, 8], ⟨24, true, (210529/1000000)⟩⟩, ⟨.polynomial 2, [82, 53, 80, 55, 9], ⟨29, true, (54731/500000)⟩⟩, ⟨.polynomial 3, [60, 54, 58, 55, 15], ⟨269, true, (38449/250000)⟩⟩, ⟨.polynomial 4, [80, 52, 76, 54, 30], ⟨358, true, (120197/1000000)⟩⟩, ⟨.polynomial 5, [82, 51, 79, 54, 29], ⟨346, true, (62783/500000)⟩⟩, ⟨.polynomial 6, [81, 54, 78, 55, 32], ⟨138, true, (105367/500000)⟩⟩, ⟨.polynomial 7, [83, 53, 81, 54, 31], ⟨356, true, (174079/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (174079/1000000)⟩, ⟨138, true, (105367/500000)⟩, ⟨346, true, (62783/500000)⟩, ⟨358, true, (120197/1000000)⟩, ⟨269, true, (38449/250000)⟩, ⟨29, true, (54731/500000)⟩, ⟨24, true, (210529/1000000)⟩, ⟨357, false, (503539/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 62, 76, 72, 36], ⟨357, true, (70109/500000)⟩⟩, ⟨.polynomial 9, [84, 43, 75, 56, 12], ⟨15, true, (56243/500000)⟩⟩, ⟨.polynomial 10, [85, 40, 76, 3, 29], ⟨139, true, (129903/1000000)⟩⟩, ⟨.polynomial 11, [84, 65, 79, 73, 10], ⟨27, true, (51529/500000)⟩⟩, ⟨.polynomial 12, [9, 42, 78, 63, 30], ⟨129, true, (21769/200000)⟩⟩, ⟨.polynomial 13, [73, 42, 64, 57, 15], ⟨279, true, (140603/1000000)⟩⟩, ⟨.polynomial 14, [73, 86, 56, 96, 70, 90, 40], ⟨258, true, (305457/1000000)⟩⟩, ⟨.polynomial 15, [73, 89, 55, 97, 72, 90, 41], ⟨126, true, (7663/62500)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (7663/62500)⟩, ⟨258, true, (305457/1000000)⟩, ⟨279, true, (140603/1000000)⟩, ⟨129, true, (21769/200000)⟩, ⟨27, true, (51529/500000)⟩, ⟨139, true, (129903/1000000)⟩, ⟨15, true, (56243/500000)⟩, ⟨357, true, (70109/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 98, 67, 91, 3, 88, 23], ⟨39, true, (302347/1000000)⟩⟩, ⟨.polynomial 17, [92, 74, 63, 15, 91, 75, 34], ⟨16, true, (28841/200000)⟩⟩, ⟨.polynomial 18, [47, 82, 61, 72, 62, 3, 26], ⟨378, true, (53423/500000)⟩⟩, ⟨.polynomial 19, [69, 98, 90, 82, 95, 76, 45], ⟨256, true, (1931/15625)⟩⟩, ⟨.polynomial 20, [97, 74, 70, 8, 91, 82, 45], ⟨247, true, (141361/1000000)⟩⟩, ⟨.polynomial 21, [19, 13, 78, 97, 100, 71, 37], ⟨46, true, (75021/500000)⟩⟩, ⟨.polynomial 22, [79, 15, 74, 71, 78, 68, 37], ⟨468, true, (28823/200000)⟩⟩, ⟨.polynomial 23, [53, 86, 74, 69, 10, 68, 30], ⟨369, true, (121707/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (121707/1000000)⟩, ⟨468, true, (28823/200000)⟩, ⟨46, true, (75021/500000)⟩, ⟨247, true, (141361/1000000)⟩, ⟨256, true, (1931/15625)⟩, ⟨378, true, (53423/500000)⟩, ⟨16, true, (28841/200000)⟩, ⟨39, true, (302347/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [105, 68, 78, 7, 92, 84, 28], ⟨27, true, (106461/1000000)⟩⟩, ⟨.polynomial 25, [75, 90, 96, 70, 101, 2, 51], ⟨568, true, (83269/500000)⟩⟩, ⟨.polynomial 26, [102, 57, 16, 70, 101, 59, 31], ⟨79, true, (1153/10000)⟩⟩, ⟨.polynomial 27, [2, 95, 81], ⟨25, true, (292461/1000000)⟩⟩, ⟨.polynomial 28, [102, 6, 22], ⟨34, true, (11519/31250)⟩⟩, ⟨.polynomial 29, [103, 11, 75], ⟨13, true, (66041/200000)⟩⟩, ⟨.polynomial 30, [93, 87, 24], ⟨234, true, (155783/500000)⟩⟩, ⟨.polynomial 31, [94, 11, 23], ⟨235, true, (390663/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (390663/1000000)⟩, ⟨234, true, (155783/500000)⟩, ⟨13, true, (66041/200000)⟩, ⟨34, true, (11519/31250)⟩, ⟨25, true, (292461/1000000)⟩, ⟨79, true, (1153/10000)⟩, ⟨568, true, (83269/500000)⟩, ⟨27, true, (106461/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [95, 16, 78], ⟨123, true, (4822/15625)⟩⟩, ⟨.polynomial 33, [96, 29, 9], ⟨239, true, (368503/1000000)⟩⟩, ⟨.polynomial 34, [91, 86, 11], ⟨248, true, (66023/200000)⟩⟩, ⟨.polynomial 35, [15, 87, 9], ⟨258, true, (191561/500000)⟩⟩, ⟨.polynomial 36, [90, 22, 69], ⟨259, true, (326603/1000000)⟩⟩, ⟨.polynomial 37, [28, 81, 70], ⟨359, true, (163109/500000)⟩⟩, ⟨.polynomial 38, [19, 82, 67], ⟨389, true, (146423/500000)⟩⟩, ⟨.polynomial 39, [2, 67], ⟨59, true, (12057/100000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (12057/100000)⟩, ⟨389, true, (146423/500000)⟩, ⟨359, true, (163109/500000)⟩, ⟨259, true, (326603/1000000)⟩, ⟨258, true, (191561/500000)⟩, ⟨248, true, (66023/200000)⟩, ⟨239, true, (368503/1000000)⟩, ⟨123, true, (4822/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [113, 63], ⟨78, true, (29819/200000)⟩⟩, ⟨.polynomial 41, [8, 55], ⟨127, true, (131063/1000000)⟩⟩, ⟨.polynomial 42, [4, 44], ⟨589, true, (120991/1000000)⟩⟩, ⟨.polynomial 43, [12], ⟨123, true, (155783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 98, 112, 19, 120, 12], ⟨357, true, (15631/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 99, 113, 20, 112, 9], ⟨578, true, (58197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 98, 111, 125, 117, 105, 88], ⟨456, true, (29227/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [71, 93, 29, 121, 18, 96], ⟨346, true, (31841/250000)⟩⟩]
def state5 : List Endpoint := [⟨346, true, (31841/250000)⟩, ⟨456, true, (29227/200000)⟩, ⟨578, true, (58197/500000)⟩, ⟨357, true, (15631/100000)⟩, ⟨123, true, (155783/500000)⟩, ⟨589, true, (120991/1000000)⟩, ⟨127, true, (131063/1000000)⟩, ⟨78, true, (29819/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨346, true, (31841/250000)⟩, ⟨456, true, (29227/200000)⟩, ⟨578, true, (58197/500000)⟩, ⟨357, true, (15631/100000)⟩, ⟨123, true, (155783/500000)⟩, ⟨589, true, (120991/1000000)⟩, ⟨127, true, (131063/1000000)⟩, ⟨78, true, (29819/200000)⟩, ⟨59, true, (12057/100000)⟩, ⟨389, true, (146423/500000)⟩, ⟨259, true, (326603/1000000)⟩, ⟨248, true, (66023/200000)⟩, ⟨239, true, (368503/1000000)⟩, ⟨235, true, (390663/1000000)⟩, ⟨234, true, (155783/500000)⟩, ⟨13, true, (66041/200000)⟩, ⟨25, true, (292461/1000000)⟩, ⟨79, true, (1153/10000)⟩, ⟨46, true, (75021/500000)⟩, ⟨247, true, (141361/1000000)⟩, ⟨256, true, (1931/15625)⟩, ⟨16, true, (28841/200000)⟩, ⟨126, true, (7663/62500)⟩, ⟨279, true, (140603/1000000)⟩, ⟨129, true, (21769/200000)⟩, ⟨139, true, (129903/1000000)⟩, ⟨356, true, (174079/1000000)⟩, ⟨358, true, (120197/1000000)⟩, ⟨269, true, (38449/250000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨148, false, (747239460873/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨124, false, (43808442919/50000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (63160501999/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (388354012179/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (16982339213/40000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 20, 21, 26, 27, 28, 30, 32, 34, 35, 37, 40, 43, 44, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 105, 106, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [48, 66, 21, 86, 80, 27, 57], ⟨568, true, (190997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 66, 79, 87, 84, 70, 61], ⟨146, true, (328161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [49, 67, 80, 88, 81, 27, 56], ⟨169, true, (136521/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [48, 62, 20, 85, 92, 77, 31], ⟨267, true, (12483/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [49, 63, 21, 86, 89, 72, 13], ⟨378, true, (27313/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [49, 7, 12, 86, 84, 61, 59], ⟨179, true, (56411/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [49, 59, 23, 13, 90, 69, 68], ⟨457, true, (112801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 7, 81, 84, 23, 94, 91], ⟨56, true, (170129/500000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (170129/500000)⟩, ⟨457, true, (112801/1000000)⟩, ⟨179, true, (56411/500000)⟩, ⟨378, true, (27313/200000)⟩, ⟨267, true, (12483/125000)⟩, ⟨169, true, (136521/1000000)⟩, ⟨146, true, (328161/1000000)⟩, ⟨568, true, (190997/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [50, 8, 82, 85, 98, 23, 91], ⟨16, true, (38203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 9, 83, 86, 81, 12, 2], ⟨567, true, (52373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 76, 32, 87, 21, 78, 70], ⟨468, true, (152751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 77, 33, 88, 34, 75, 5], ⟨679, true, (102521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 73, 18, 31, 22, 74, 68], ⟨579, true, (23559/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 4,1, true⟩, [52, 2, 84, 87, 53, 43], ⟨146, false, (14667/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 72, 20, 86, 28, 84, 83], ⟨347, true, (191671/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 73, 21, 87, 89, 16, 13], ⟨467, true, (64057/500000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (64057/500000)⟩, ⟨347, true, (191671/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨579, true, (23559/200000)⟩, ⟨679, true, (102521/1000000)⟩, ⟨468, true, (152751/1000000)⟩, ⟨567, true, (52373/500000)⟩, ⟨16, true, (38203/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [53, 74, 22, 88, 27, 79, 76], ⟨478, true, (3523/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 76, 81, 2, 32, 100, 96], ⟨17, true, (140951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 77, 82, 3, 22, 93, 42], ⟨127, true, (179623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 78, 83, 4, 85, 17, 16], ⟨167, true, (8113/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [49, 75, 22, 78, 36, 110, 108], ⟨27, true, (34159/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 76, 23, 79, 108, 36, 106], ⟨37, true, (66647/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 77, 24, 80, 48, 88, 87], ⟨367, true, (51089/500000)⟩⟩, ⟨.polynomial 44, [34, 74], ⟨48, true, (245091/1000000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (245091/1000000)⟩, ⟨367, true, (51089/500000)⟩, ⟨37, true, (66647/200000)⟩, ⟨27, true, (34159/250000)⟩, ⟨167, true, (8113/62500)⟩, ⟨127, true, (179623/1000000)⟩, ⟨17, true, (140951/1000000)⟩, ⟨478, true, (3523/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [111, 71], ⟨58, true, (437847/1000000)⟩⟩, ⟨.polynomial 46, [40, 72], ⟨18, true, (245169/1000000)⟩⟩, ⟨.polynomial 47, [80, 57], ⟨139, true, (1137/6250)⟩⟩, ⟨.polynomial 48, [4, 17], ⟨35, true, (356887/500000)⟩⟩, ⟨.polynomial 49, [24, 16], ⟨289, true, (141847/200000)⟩⟩, ⟨.polynomial 50, [8, 110, 101], ⟨25, true, (80659/250000)⟩⟩, ⟨.polynomial 51, [116, 48, 30], ⟨34, true, (185203/500000)⟩⟩, ⟨.polynomial 52, [117, 22, 97], ⟨13, true, (84703/250000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (84703/250000)⟩, ⟨34, true, (185203/500000)⟩, ⟨25, true, (80659/250000)⟩, ⟨289, true, (141847/200000)⟩, ⟨35, true, (356887/500000)⟩, ⟨139, true, (1137/6250)⟩, ⟨18, true, (245169/1000000)⟩, ⟨58, true, (437847/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨13, true, (84703/250000)⟩, ⟨34, true, (185203/500000)⟩, ⟨25, true, (80659/250000)⟩, ⟨289, true, (141847/200000)⟩, ⟨35, true, (356887/500000)⟩, ⟨139, true, (1137/6250)⟩, ⟨18, true, (245169/1000000)⟩, ⟨58, true, (437847/1000000)⟩, ⟨48, true, (245091/1000000)⟩, ⟨367, true, (51089/500000)⟩, ⟨37, true, (66647/200000)⟩, ⟨27, true, (34159/250000)⟩, ⟨167, true, (8113/62500)⟩, ⟨127, true, (179623/1000000)⟩, ⟨17, true, (140951/1000000)⟩, ⟨478, true, (3523/25000)⟩, ⟨467, true, (64057/500000)⟩, ⟨146, false, (14667/20000)⟩, ⟨579, true, (23559/200000)⟩, ⟨679, true, (102521/1000000)⟩, ⟨468, true, (152751/1000000)⟩, ⟨567, true, (52373/500000)⟩, ⟨56, true, (170129/500000)⟩, ⟨457, true, (112801/1000000)⟩, ⟨179, true, (56411/500000)⟩, ⟨378, true, (27313/200000)⟩, ⟨267, true, (12483/125000)⟩, ⟨568, true, (190997/1000000)⟩, ⟨589, true, (120991/1000000)⟩, ⟨59, true, (12057/100000)⟩, ⟨239, true, (368503/1000000)⟩, ⟨235, true, (390663/1000000)⟩, ⟨256, true, (1931/15625)⟩, ⟨129, true, (21769/200000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (388354012179/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 37, 40, 44, 45, 52, 56, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 117, 118, 120, 121, 122, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [81, 80, 23], ⟨45, true, (298801/1000000)⟩⟩, ⟨.polynomial 54, [82, 15, 62], ⟨14, true, (326951/1000000)⟩⟩, ⟨.polynomial 55, [79, 28, 11], ⟨237, true, (147521/500000)⟩⟩, ⟨.polynomial 56, [77, 74, 23], ⟨248, true, (338751/1000000)⟩⟩, ⟨.polynomial 57, [36, 75, 31], ⟨258, true, (407581/1000000)⟩⟩, ⟨.polynomial 58, [30, 69, 61], ⟨389, true, (64513/200000)⟩⟩, ⟨.polynomial 59, [67, 22, 18], ⟨146, true, (175461/500000)⟩⟩, ⟨.polynomial 60, [68, 22, 64], ⟨148, true, (8173/25000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (8173/25000)⟩, ⟨146, true, (175461/500000)⟩, ⟨389, true, (64513/200000)⟩, ⟨258, true, (407581/1000000)⟩, ⟨248, true, (338751/1000000)⟩, ⟨237, true, (147521/500000)⟩, ⟨14, true, (326951/1000000)⟩, ⟨45, true, (298801/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [67, 29, 20], ⟨156, true, (163777/500000)⟩⟩, ⟨.polynomial 62, [30, 27, 28], ⟨569, true, (162531/500000)⟩⟩, ⟨.polynomial 63, [67, 34, 66], ⟨189, true, (149411/500000)⟩⟩, ⟨.polynomial 64, [15, 90, 11, 40, 60], ⟨15, true, (129593/1000000)⟩⟩, ⟨.polynomial 1, [98, 8, 96, 87, 50], ⟨24, true, (217251/1000000)⟩⟩, ⟨.polynomial 2, [99, 16, 97, 46, 51], ⟨29, true, (29131/250000)⟩⟩, ⟨.polynomial 3, [88, 17, 87, 85, 57], ⟨269, true, (155961/1000000)⟩⟩, ⟨.polynomial 4, [19, 83, 97, 85, 68], ⟨358, true, (15303/125000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (15303/125000)⟩, ⟨269, true, (155961/1000000)⟩, ⟨29, true, (29131/250000)⟩, ⟨24, true, (217251/1000000)⟩, ⟨15, true, (129593/1000000)⟩, ⟨189, true, (149411/500000)⟩, ⟨569, true, (162531/500000)⟩, ⟨156, true, (163777/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [20, 82, 99, 83, 67], ⟨356, true, (176879/1000000)⟩⟩, ⟨.polynomial 65, [17, 1, 99, 84, 69], ⟨138, true, (54487/250000)⟩⟩, ⟨.polynomial 66, [20, 88, 17, 49, 70], ⟨245, true, (44797/250000)⟩⟩, ⟨.polynomial 8, [23, 91, 99, 50, 74], ⟨357, true, (159159/1000000)⟩⟩, ⟨.polynomial 67, [16, 48, 23, 83, 60], ⟨489, true, (6491/50000)⟩⟩, ⟨.polynomial 12, [7, 10, 100, 24, 67], ⟨129, true, (57683/500000)⟩⟩, ⟨.polynomial 13, [52, 78, 25, 86, 57], ⟨279, true, (77869/500000)⟩⟩, ⟨.polynomial 15, [98, 106, 16, 110, 97, 23, 76], ⟨126, true, (68721/500000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (68721/500000)⟩, ⟨279, true, (77869/500000)⟩, ⟨129, true, (57683/500000)⟩, ⟨489, true, (6491/50000)⟩, ⟨357, true, (159159/1000000)⟩, ⟨245, true, (44797/250000)⟩, ⟨138, true, (54487/250000)⟩, ⟨356, true, (176879/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [5, 102, 87, 109, 20, 46, 64], ⟨46, true, (34129/200000)⟩⟩, ⟨.polynomial 17, [25, 99, 91, 12, 108, 100, 70], ⟨16, true, (19201/125000)⟩⟩, ⟨.polynomial 18, [82, 57, 20, 98, 90, 21, 65], ⟨378, true, (34673/250000)⟩⟩, ⟨.polynomial 19, [97, 112, 26, 104, 31, 101, 80], ⟨256, true, (128041/1000000)⟩⟩, ⟨.polynomial 20, [29, 100, 98, 39, 27, 25, 80], ⟨247, true, (79729/500000)⟩⟩, ⟨.polynomial 69, [98, 100, 22, 105, 95, 25, 67], ⟨346, true, (68651/500000)⟩⟩, ⟨.polynomial 22, [104, 12, 101, 99, 26, 96, 74], ⟨468, true, (38393/250000)⟩⟩, ⟨.polynomial 23, [20, 108, 34, 97, 9, 96, 69], ⟨369, true, (25277/200000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (25277/200000)⟩, ⟨468, true, (38393/250000)⟩, ⟨346, true, (68651/500000)⟩, ⟨247, true, (79729/500000)⟩, ⟨256, true, (128041/1000000)⟩, ⟨378, true, (34673/250000)⟩, ⟨16, true, (19201/125000)⟩, ⟨46, true, (34129/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [28, 50, 11, 104, 35, 55, 74], ⟨578, true, (150657/1000000)⟩⟩, ⟨.polynomial 71, [17, 7, 40, 99, 115, 24, 85], ⟨168, true, (34473/200000)⟩⟩, ⟨.polynomial 26, [38, 58, 22, 98, 34, 52, 70], ⟨79, true, (75663/500000)⟩⟩, ⟨.polynomial 28, [118, 10, 5], ⟨34, true, (400947/1000000)⟩⟩, ⟨.polynomial 29, [119, 10, 102], ⟨13, true, (42451/125000)⟩⟩, ⟨.polynomial 30, [114, 111, 7], ⟨234, true, (161651/500000)⟩⟩, ⟨.polynomial 31, [115, 10, 21], ⟨235, true, (2487/6250)⟩⟩, ⟨.polynomial 32, [116, 15, 105], ⟨123, true, (161721/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (161721/500000)⟩, ⟨235, true, (2487/6250)⟩, ⟨234, true, (161651/500000)⟩, ⟨13, true, (42451/125000)⟩, ⟨34, true, (400947/1000000)⟩, ⟨79, true, (75663/500000)⟩, ⟨168, true, (34473/200000)⟩, ⟨578, true, (150657/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨123, true, (161721/500000)⟩, ⟨235, true, (2487/6250)⟩, ⟨234, true, (161651/500000)⟩, ⟨13, true, (42451/125000)⟩, ⟨34, true, (400947/1000000)⟩, ⟨79, true, (75663/500000)⟩, ⟨168, true, (34473/200000)⟩, ⟨578, true, (150657/1000000)⟩, ⟨369, true, (25277/200000)⟩, ⟨468, true, (38393/250000)⟩, ⟨346, true, (68651/500000)⟩, ⟨247, true, (79729/500000)⟩, ⟨256, true, (128041/1000000)⟩, ⟨378, true, (34673/250000)⟩, ⟨16, true, (19201/125000)⟩, ⟨126, true, (68721/500000)⟩, ⟨279, true, (77869/500000)⟩, ⟨129, true, (57683/500000)⟩, ⟨357, true, (159159/1000000)⟩, ⟨245, true, (44797/250000)⟩, ⟨356, true, (176879/1000000)⟩, ⟨358, true, (15303/125000)⟩, ⟨269, true, (155961/1000000)⟩, ⟨189, true, (149411/500000)⟩, ⟨569, true, (162531/500000)⟩, ⟨148, true, (8173/25000)⟩, ⟨14, true, (326951/1000000)⟩, ⟨45, true, (298801/1000000)⟩, ⟨25, true, (80659/250000)⟩, ⟨289, true, (141847/200000)⟩, ⟨35, true, (356887/500000)⟩, ⟨139, true, (1137/6250)⟩, ⟨18, true, (245169/1000000)⟩, ⟨58, true, (437847/1000000)⟩, ⟨48, true, (245091/1000000)⟩, ⟨37, true, (66647/200000)⟩, ⟨27, true, (34159/250000)⟩, ⟨127, true, (179623/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨579, true, (23559/200000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 29, 30, 32, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [82, 22, 8], ⟨239, true, (187673/500000)⟩⟩, ⟨.polynomial 34, [80, 78, 10], ⟨248, true, (84893/250000)⟩⟩, ⟨.polynomial 72, [13, 18, 68], ⟨249, true, (102049/250000)⟩⟩, ⟨.polynomial 36, [81, 19, 42], ⟨259, true, (366533/1000000)⟩⟩, ⟨.polynomial 73, [19, 81, 10], ⟨128, true, (402807/1000000)⟩⟩, ⟨.polynomial 37, [23, 75, 44], ⟨359, true, (184977/500000)⟩⟩, ⟨.polynomial 38, [19, 76, 68], ⟨389, true, (81173/250000)⟩⟩, ⟨.polynomial 74, [72, 14, 70], ⟨158, true, (336657/1000000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (336657/1000000)⟩, ⟨389, true, (81173/250000)⟩, ⟨359, true, (184977/500000)⟩, ⟨128, true, (402807/1000000)⟩, ⟨259, true, (366533/1000000)⟩, ⟨249, true, (102049/250000)⟩, ⟨248, true, (84893/250000)⟩, ⟨239, true, (187673/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [4, 69], ⟨59, true, (135311/1000000)⟩⟩, ⟨.polynomial 40, [44, 65], ⟨78, true, (89039/500000)⟩⟩, ⟨.polynomial 42, [4, 51], ⟨589, true, (137213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 96, 47, 41, 12], ⟨357, true, (32041/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 97, 48, 46, 10, 81], ⟨478, true, (150451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 90, 96, 103, 40, 32, 82], ⟨456, true, (150003/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 86, 28, 102, 47, 35, 6], ⟨568, true, (49357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 86, 98, 103, 41, 90, 40], ⟨146, true, (366731/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (366731/1000000)⟩, ⟨568, true, (49357/250000)⟩, ⟨456, true, (150003/1000000)⟩, ⟨478, true, (150451/1000000)⟩, ⟨357, true, (32041/200000)⟩, ⟨589, true, (137213/1000000)⟩, ⟨78, true, (89039/500000)⟩, ⟨59, true, (135311/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [72, 87, 99, 104, 100, 47, 39], ⟨169, true, (150547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [71, 83, 22, 103, 107, 96, 39], ⟨267, true, (25027/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [72, 84, 23, 104, 105, 92, 11], ⟨378, true, (140161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 26, 9, 104, 103, 83, 42], ⟨179, true, (22987/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [72, 82, 25, 10, 47, 89, 88], ⟨457, true, (11491/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 31, 100, 103, 49, 51, 48], ⟨56, true, (362423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [73, 32, 101, 104, 113, 25, 48], ⟨16, true, (80459/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 33, 102, 105, 101, 11, 2], ⟨567, true, (52797/500000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (52797/500000)⟩, ⟨16, true, (80459/500000)⟩, ⟨56, true, (362423/1000000)⟩, ⟨457, true, (11491/100000)⟩, ⟨179, true, (22987/200000)⟩, ⟨378, true, (140161/1000000)⟩, ⟨267, true, (25027/250000)⟩, ⟨169, true, (150547/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [74, 96, 39, 106, 22, 98, 49], ⟨468, true, (160853/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 97, 40, 107, 41, 95, 5], ⟨679, true, (104957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 98, 41, 108, 55, 19, 49], ⟨689, true, (181089/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [76, 2, 104, 106, 24, 56], ⟨269, true, (7939/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [75, 93, 65, 106, 30, 104, 103], ⟨347, true, (193001/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [76, 94, 66, 107, 108, 15, 13], ⟨467, true, (136471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 96, 100, 1, 102, 14, 13], ⟨167, true, (137547/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [72, 93, 101, 12, 34, 63, 115], ⟨17, true, (241/1600)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (241/1600)⟩, ⟨167, true, (137547/1000000)⟩, ⟨467, true, (136471/1000000)⟩, ⟨347, true, (193001/1000000)⟩, ⟨269, true, (7939/50000)⟩, ⟨689, true, (181089/500000)⟩, ⟨679, true, (104957/1000000)⟩, ⟨468, true, (160853/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨17, true, (241/1600)⟩, ⟨167, true, (137547/1000000)⟩, ⟨467, true, (136471/1000000)⟩, ⟨269, true, (7939/50000)⟩, ⟨689, true, (181089/500000)⟩, ⟨679, true, (104957/1000000)⟩, ⟨468, true, (160853/1000000)⟩, ⟨567, true, (52797/500000)⟩, ⟨16, true, (80459/500000)⟩, ⟨56, true, (362423/1000000)⟩, ⟨457, true, (11491/100000)⟩, ⟨179, true, (22987/200000)⟩, ⟨378, true, (140161/1000000)⟩, ⟨267, true, (25027/250000)⟩, ⟨568, true, (49357/250000)⟩, ⟨478, true, (150451/1000000)⟩, ⟨589, true, (137213/1000000)⟩, ⟨59, true, (135311/1000000)⟩, ⟨128, true, (402807/1000000)⟩, ⟨248, true, (84893/250000)⟩, ⟨239, true, (187673/500000)⟩, ⟨123, true, (161721/500000)⟩, ⟨235, true, (2487/6250)⟩, ⟨13, true, (42451/125000)⟩, ⟨34, true, (400947/1000000)⟩, ⟨578, true, (150657/1000000)⟩, ⟨369, true, (25277/200000)⟩, ⟨247, true, (79729/500000)⟩, ⟨256, true, (128041/1000000)⟩, ⟨129, true, (57683/500000)⟩, ⟨356, true, (176879/1000000)⟩, ⟨189, true, (149411/500000)⟩, ⟨569, true, (162531/500000)⟩, ⟨25, true, (80659/250000)⟩, ⟨289, true, (141847/200000)⟩, ⟨35, true, (356887/500000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 21, 23, 27, 30, 31, 32, 33, 35, 36, 39, 40, 43, 44, 49, 52, 55, 56, 60, 61, 62, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [38, 59, 67, 12, 21, 18, 29], ⟨127, true, (18697/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [39, 60, 68, 13, 21, 35], ⟨279, true, (156727/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 3, 4, 66, 67, 63, 34], ⟨579, true, (122429/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [40, 63, 28, 65, 36, 91, 89], ⟨27, true, (35013/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 64, 29, 66, 39, 27, 88], ⟨37, true, (169667/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 65, 30, 67, 35, 74, 73], ⟨367, true, (20499/200000)⟩⟩, ⟨.polynomial 44, [25, 63], ⟨48, true, (252113/1000000)⟩⟩, ⟨.polynomial 45, [42, 60], ⟨58, true, (225161/500000)⟩⟩]
def state19 : List Endpoint := [⟨58, true, (225161/500000)⟩, ⟨48, true, (252113/1000000)⟩, ⟨367, true, (20499/200000)⟩, ⟨37, true, (169667/500000)⟩, ⟨27, true, (35013/250000)⟩, ⟨579, true, (122429/1000000)⟩, ⟨279, true, (156727/1000000)⟩, ⟨127, true, (18697/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [31, 61], ⟨18, true, (5043/20000)⟩⟩, ⟨.polynomial 47, [40, 47], ⟨139, true, (38969/200000)⟩⟩, ⟨.polynomial 48, [4, 17], ⟨35, true, (714939/1000000)⟩⟩, ⟨.polynomial 49, [24, 16], ⟨289, true, (142383/200000)⟩⟩, ⟨.polynomial 50, [8, 94, 87], ⟨25, true, (81513/250000)⟩⟩, ⟨.polynomial 52, [98, 21, 82], ⟨13, true, (173459/500000)⟩⟩, ⟨.polynomial 53, [97, 96, 24], ⟨45, true, (30091/100000)⟩⟩, ⟨.polynomial 54, [98, 15, 79], ⟨14, true, (2693/8000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (2693/8000)⟩, ⟨45, true, (30091/100000)⟩, ⟨13, true, (173459/500000)⟩, ⟨25, true, (81513/250000)⟩, ⟨289, true, (142383/200000)⟩, ⟨35, true, (714939/1000000)⟩, ⟨139, true, (38969/200000)⟩, ⟨18, true, (5043/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [95, 29, 10], ⟨237, true, (295603/1000000)⟩⟩, ⟨.polynomial 75, [96, 20, 43], ⟨239, true, (75633/200000)⟩⟩, ⟨.polynomial 56, [94, 92, 24], ⟨248, true, (346853/1000000)⟩⟩, ⟨.polynomial 76, [46, 17, 82], ⟨249, true, (81837/200000)⟩⟩, ⟨.polynomial 57, [48, 94, 34], ⟨258, true, (418469/1000000)⟩⟩, ⟨.polynomial 58, [33, 88, 80], ⟨389, true, (326161/1000000)⟩⟩, ⟨.polynomial 59, [86, 24, 23], ⟨146, true, (183509/500000)⟩⟩, ⟨.polynomial 60, [87, 38, 83], ⟨148, true, (336451/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (336451/1000000)⟩, ⟨146, true, (183509/500000)⟩, ⟨389, true, (326161/1000000)⟩, ⟨258, true, (418469/1000000)⟩, ⟨249, true, (81837/200000)⟩, ⟨248, true, (346853/1000000)⟩, ⟨239, true, (75633/200000)⟩, ⟨237, true, (295603/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [31, 21, 29], ⟨569, true, (16649/50000)⟩⟩, ⟨.polynomial 63, [85, 36, 84], ⟨189, true, (60187/200000)⟩⟩, ⟨.polynomial 64, [15, 107, 12, 43, 78], ⟨15, true, (27417/200000)⟩⟩, ⟨.polynomial 2, [115, 15, 113, 56, 68], ⟨29, true, (59513/500000)⟩⟩, ⟨.polynomial 3, [104, 16, 8, 102, 74], ⟨269, true, (79651/500000)⟩⟩, ⟨.polynomial 4, [18, 100, 113, 102, 85], ⟨358, true, (24511/200000)⟩⟩, ⟨.polynomial 7, [19, 99, 115, 100, 84], ⟨356, true, (44261/250000)⟩⟩, ⟨.polynomial 66, [18, 104, 16, 53, 86], ⟨245, true, (45777/250000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (45777/250000)⟩, ⟨356, true, (44261/250000)⟩, ⟨358, true, (24511/200000)⟩, ⟨269, true, (79651/500000)⟩, ⟨29, true, (59513/500000)⟩, ⟨15, true, (27417/200000)⟩, ⟨189, true, (60187/200000)⟩, ⟨569, true, (16649/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 8, [21, 107, 114, 54, 90], ⟨357, true, (160373/1000000)⟩⟩, ⟨.polynomial 67, [14, 49, 21, 99, 76], ⟨489, true, (69071/500000)⟩⟩, ⟨.polynomial 12, [6, 8, 115, 22, 83], ⟨129, true, (23359/200000)⟩⟩, ⟨.polynomial 13, [17, 94, 23, 102, 73], ⟨279, true, (157521/1000000)⟩⟩, ⟨.polynomial 15, [113, 121, 13, 125, 112, 22, 92], ⟨126, true, (17521/125000)⟩⟩, ⟨.polynomial 68, [5, 117, 103, 124, 18, 46, 80], ⟨46, true, (91883/500000)⟩⟩, ⟨.polynomial 18, [97, 60, 16, 113, 105, 17, 80], ⟨378, true, (70691/500000)⟩⟩, ⟨.polynomial 19, [112, 126, 24, 118, 28, 115, 95], ⟨256, true, (12841/100000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (12841/100000)⟩, ⟨378, true, (70691/500000)⟩, ⟨46, true, (91883/500000)⟩, ⟨126, true, (17521/125000)⟩, ⟨279, true, (157521/1000000)⟩, ⟨129, true, (23359/200000)⟩, ⟨489, true, (69071/500000)⟩, ⟨357, true, (160373/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨256, true, (12841/100000)⟩, ⟨378, true, (70691/500000)⟩, ⟨46, true, (91883/500000)⟩, ⟨126, true, (17521/125000)⟩, ⟨279, true, (157521/1000000)⟩, ⟨129, true, (23359/200000)⟩, ⟨489, true, (69071/500000)⟩, ⟨357, true, (160373/1000000)⟩, ⟨245, true, (45777/250000)⟩, ⟨356, true, (44261/250000)⟩, ⟨358, true, (24511/200000)⟩, ⟨269, true, (79651/500000)⟩, ⟨15, true, (27417/200000)⟩, ⟨189, true, (60187/200000)⟩, ⟨569, true, (16649/50000)⟩, ⟨148, true, (336451/1000000)⟩, ⟨146, true, (183509/500000)⟩, ⟨248, true, (346853/1000000)⟩, ⟨237, true, (295603/1000000)⟩, ⟨14, true, (2693/8000)⟩, ⟨45, true, (30091/100000)⟩, ⟨13, true, (173459/500000)⟩, ⟨25, true, (81513/250000)⟩, ⟨289, true, (142383/200000)⟩, ⟨35, true, (714939/1000000)⟩, ⟨139, true, (38969/200000)⟩, ⟨18, true, (5043/20000)⟩, ⟨58, true, (225161/500000)⟩, ⟨48, true, (252113/1000000)⟩, ⟨37, true, (169667/500000)⟩, ⟨27, true, (35013/250000)⟩, ⟨579, true, (122429/1000000)⟩, ⟨127, true, (18697/100000)⟩, ⟨689, true, (181089/500000)⟩, ⟨16, true, (80459/500000)⟩, ⟨457, true, (11491/100000)⟩, ⟨179, true, (22987/200000)⟩, ⟨34, true, (400947/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 44, 48, 50, 51, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [37, 77, 75, 30, 20, 18, 57], ⟨247, true, (41023/250000)⟩⟩, ⟨.polynomial 69, [75, 77, 17, 81, 72, 18, 44], ⟨346, true, (17503/125000)⟩⟩, ⟨.polynomial 23, [15, 83, 25, 73, 7, 72, 45], ⟨369, true, (25417/200000)⟩⟩, ⟨.polynomial 70, [20, 34, 9, 80, 26, 38, 50], ⟨578, true, (39131/250000)⟩⟩, ⟨.polynomial 77, [25, 37, 29, 86, 87, 74, 58], ⟨168, true, (184199/1000000)⟩⟩, ⟨.polynomial 26, [29, 41, 17, 74, 26, 36, 46], ⟨79, true, (39231/250000)⟩⟩, ⟨.polynomial 28, [93, 8, 4], ⟨34, true, (41679/100000)⟩⟩, ⟨.polynomial 30, [88, 85, 5], ⟨234, true, (40753/125000)⟩⟩]
def state24 : List Endpoint := [⟨234, true, (40753/125000)⟩, ⟨34, true, (41679/100000)⟩, ⟨79, true, (39231/250000)⟩, ⟨168, true, (184199/1000000)⟩, ⟨578, true, (39131/250000)⟩, ⟨369, true, (25417/200000)⟩, ⟨346, true, (17503/125000)⟩, ⟨247, true, (41023/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [89, 8, 17], ⟨235, true, (199227/500000)⟩⟩, ⟨.polynomial 32, [90, 12, 80], ⟨123, true, (40771/125000)⟩⟩, ⟨.polynomial 33, [91, 21, 7], ⟨239, true, (379387/1000000)⟩⟩, ⟨.polynomial 72, [10, 15, 76], ⟨249, true, (414613/1000000)⟩⟩, ⟨.polynomial 36, [89, 16, 43], ⟨259, true, (7459/20000)⟩⟩, ⟨.polynomial 73, [16, 89, 8], ⟨128, true, (417367/1000000)⟩⟩, ⟨.polynomial 37, [21, 83, 45], ⟨359, true, (187901/500000)⟩⟩, ⟨.polynomial 38, [16, 84, 76], ⟨389, true, (163691/500000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (163691/500000)⟩, ⟨359, true, (187901/500000)⟩, ⟨128, true, (417367/1000000)⟩, ⟨259, true, (7459/20000)⟩, ⟨249, true, (414613/1000000)⟩, ⟨239, true, (379387/1000000)⟩, ⟨123, true, (40771/125000)⟩, ⟨235, true, (199227/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [80, 12, 78], ⟨158, true, (85631/250000)⟩⟩, ⟨.polynomial 39, [4, 77], ⟨59, true, (1721/12500)⟩⟩, ⟨.polynomial 40, [47, 73], ⟨78, true, (181337/1000000)⟩⟩, ⟨.polynomial 42, [4, 59], ⟨589, true, (69691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [80, 97, 104, 50, 13, 12, 95], ⟨347, true, (39127/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 98, 105, 51, 45, 12], ⟨357, true, (3209/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 99, 106, 52, 50, 39, 90], ⟨478, true, (2383/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 99, 105, 112, 43, 31, 91], ⟨456, true, (7559/50000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (7559/50000)⟩, ⟨478, true, (2383/15625)⟩, ⟨357, true, (3209/20000)⟩, ⟨347, true, (39127/200000)⟩, ⟨589, true, (69691/500000)⟩, ⟨78, true, (181337/1000000)⟩, ⟨59, true, (1721/12500)⟩, ⟨158, true, (85631/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 95, 58, 111, 51, 34, 7], ⟨568, true, (5003/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [80, 95, 107, 112, 44, 99, 40], ⟨146, true, (374429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 96, 108, 113, 109, 51, 39], ⟨169, true, (153483/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [80, 92, 21, 112, 116, 105, 38], ⟨267, true, (50243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 24, 9, 112, 111, 91, 41], ⟨179, true, (2879/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [80, 90, 23, 10, 49, 97, 96], ⟨457, true, (57567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [80, 28, 108, 111, 52, 54, 50], ⟨56, true, (45597/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [81, 29, 109, 112, 121, 52, 50], ⟨16, true, (163319/1000000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (163319/1000000)⟩, ⟨56, true, (45597/125000)⟩, ⟨457, true, (57567/500000)⟩, ⟨179, true, (2879/25000)⟩, ⟨267, true, (50243/500000)⟩, ⟨169, true, (153483/1000000)⟩, ⟨146, true, (374429/1000000)⟩, ⟨568, true, (5003/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [82, 30, 110, 113, 109, 10, 2], ⟨567, true, (105661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [82, 104, 36, 114, 50, 106, 48], ⟨468, true, (163227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 105, 37, 115, 38, 103, 5], ⟨679, true, (2631/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 106, 38, 116, 58, 19, 48], ⟨689, true, (364601/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [84, 2, 112, 114, 24, 59], ⟨269, true, (160073/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [83, 101, 69, 114, 115, 13, 11], ⟨467, true, (138121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [80, 103, 107, 17, 109, 12, 11], ⟨167, true, (139303/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [79, 100, 108, 40, 60, 65, 122], ⟨17, true, (15269/100000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (15269/100000)⟩, ⟨167, true, (139303/1000000)⟩, ⟨467, true, (138121/1000000)⟩, ⟨269, true, (160073/1000000)⟩, ⟨689, true, (364601/1000000)⟩, ⟨679, true, (2631/25000)⟩, ⟨468, true, (163227/1000000)⟩, ⟨567, true, (105661/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨17, true, (15269/100000)⟩, ⟨167, true, (139303/1000000)⟩, ⟨467, true, (138121/1000000)⟩, ⟨269, true, (160073/1000000)⟩, ⟨689, true, (364601/1000000)⟩, ⟨679, true, (2631/25000)⟩, ⟨468, true, (163227/1000000)⟩, ⟨567, true, (105661/1000000)⟩, ⟨16, true, (163319/1000000)⟩, ⟨56, true, (45597/125000)⟩, ⟨457, true, (57567/500000)⟩, ⟨179, true, (2879/25000)⟩, ⟨267, true, (50243/500000)⟩, ⟨146, true, (374429/1000000)⟩, ⟨568, true, (5003/25000)⟩, ⟨478, true, (2383/15625)⟩, ⟨589, true, (69691/500000)⟩, ⟨59, true, (1721/12500)⟩, ⟨389, true, (163691/500000)⟩, ⟨128, true, (417367/1000000)⟩, ⟨239, true, (379387/1000000)⟩, ⟨123, true, (40771/125000)⟩, ⟨235, true, (199227/500000)⟩, ⟨34, true, (41679/100000)⟩, ⟨578, true, (39131/250000)⟩, ⟨369, true, (25417/200000)⟩, ⟨247, true, (41023/250000)⟩, ⟨256, true, (12841/100000)⟩, ⟨378, true, (70691/500000)⟩, ⟨129, true, (23359/200000)⟩, ⟨356, true, (44261/250000)⟩, ⟨189, true, (60187/200000)⟩, ⟨569, true, (16649/50000)⟩, ⟨248, true, (346853/1000000)⟩, ⟨13, true, (173459/500000)⟩, ⟨25, true, (81513/250000)⟩, ⟨289, true, (142383/200000)⟩, ⟨35, true, (714939/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 20, 22, 24, 26, 29, 30, 31, 33, 36, 37, 39, 40, 41, 45, 49, 53, 54, 57, 61, 62, 63, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [40, 61, 69, 28, 21, 19, 29], ⟨127, true, (47621/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [41, 62, 70, 29, 21, 37], ⟨279, true, (78849/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 3, 4, 68, 69, 65, 34], ⟨579, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [42, 65, 27, 67, 38, 93, 91], ⟨27, true, (140439/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [43, 66, 28, 68, 41, 38, 90], ⟨37, true, (85323/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 67, 29, 69, 35, 76, 75], ⟨367, true, (51257/500000)⟩⟩, ⟨.polynomial 44, [39, 65], ⟨48, true, (128759/500000)⟩⟩, ⟨.polynomial 45, [44, 62], ⟨58, true, (451057/1000000)⟩⟩]
def state29 : List Endpoint := [⟨58, true, (451057/1000000)⟩, ⟨48, true, (128759/500000)⟩, ⟨367, true, (51257/500000)⟩, ⟨37, true, (85323/250000)⟩, ⟨27, true, (140439/1000000)⟩, ⟨579, true, (123433/1000000)⟩, ⟨279, true, (78849/500000)⟩, ⟨127, true, (47621/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [42, 63], ⟨18, true, (128789/500000)⟩⟩, ⟨.polynomial 47, [40, 49], ⟨139, true, (196223/1000000)⟩⟩, ⟨.polynomial 48, [4, 17], ⟨35, true, (28601/40000)⟩⟩, ⟨.polynomial 49, [23, 16], ⟨289, true, (11134/15625)⟩⟩, ⟨.polynomial 50, [8, 96, 89], ⟨25, true, (326439/1000000)⟩⟩, ⟨.polynomial 52, [100, 21, 84], ⟨13, true, (349319/1000000)⟩⟩, ⟨.polynomial 53, [99, 98, 24], ⟨45, true, (150567/500000)⟩⟩, ⟨.polynomial 54, [100, 15, 81], ⟨14, true, (33869/100000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (33869/100000)⟩, ⟨45, true, (150567/500000)⟩, ⟨13, true, (349319/1000000)⟩, ⟨25, true, (326439/1000000)⟩, ⟨289, true, (11134/15625)⟩, ⟨35, true, (28601/40000)⟩, ⟨139, true, (196223/1000000)⟩, ⟨18, true, (128789/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [97, 28, 10], ⟨237, true, (37/125)⟩⟩, ⟨.polynomial 75, [98, 20, 42], ⟨239, true, (190079/500000)⟩⟩, ⟨.polynomial 56, [96, 94, 24], ⟨248, true, (349227/1000000)⟩⟩, ⟨.polynomial 76, [45, 17, 84], ⟨249, true, (41479/100000)⟩⟩, ⟨.polynomial 57, [47, 96, 34], ⟨258, true, (42153/100000)⟩⟩, ⟨.polynomial 60, [87, 36, 83], ⟨148, true, (21157/62500)⟩⟩, ⟨.polynomial 62, [29, 19, 27], ⟨569, true, (167167/500000)⟩⟩, ⟨.polynomial 63, [85, 34, 84], ⟨189, true, (7529/25000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (7529/25000)⟩, ⟨569, true, (167167/500000)⟩, ⟨148, true, (21157/62500)⟩, ⟨258, true, (42153/100000)⟩, ⟨249, true, (41479/100000)⟩, ⟨248, true, (349227/1000000)⟩, ⟨239, true, (190079/500000)⟩, ⟨237, true, (37/125)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [13, 107, 10, 41, 78], ⟨15, true, (138487/1000000)⟩⟩, ⟨.polynomial 2, [115, 13, 113, 54, 68], ⟨29, true, (119583/1000000)⟩⟩, ⟨.polynomial 3, [104, 14, 6, 102, 74], ⟨269, true, (2503/15625)⟩⟩, ⟨.polynomial 4, [16, 100, 113, 102, 85], ⟨358, true, (24513/200000)⟩⟩, ⟨.polynomial 7, [17, 99, 115, 100, 84], ⟨356, true, (5533/31250)⟩⟩, ⟨.polynomial 66, [16, 104, 14, 51, 86], ⟨245, true, (183449/1000000)⟩⟩, ⟨.polynomial 8, [19, 107, 114, 52, 90], ⟨357, true, (80231/500000)⟩⟩, ⟨.polynomial 67, [12, 47, 19, 99, 76], ⟨489, true, (34883/250000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (34883/250000)⟩, ⟨357, true, (80231/500000)⟩, ⟨245, true, (183449/1000000)⟩, ⟨356, true, (5533/31250)⟩, ⟨358, true, (24513/200000)⟩, ⟨269, true, (2503/15625)⟩, ⟨29, true, (119583/1000000)⟩, ⟨15, true, (138487/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨489, true, (34883/250000)⟩, ⟨357, true, (80231/500000)⟩, ⟨245, true, (183449/1000000)⟩, ⟨356, true, (5533/31250)⟩, ⟨358, true, (24513/200000)⟩, ⟨269, true, (2503/15625)⟩, ⟨29, true, (119583/1000000)⟩, ⟨15, true, (138487/1000000)⟩, ⟨189, true, (7529/25000)⟩, ⟨569, true, (167167/500000)⟩, ⟨148, true, (21157/62500)⟩, ⟨258, true, (42153/100000)⟩, ⟨248, true, (349227/1000000)⟩, ⟨239, true, (190079/500000)⟩, ⟨237, true, (37/125)⟩, ⟨14, true, (33869/100000)⟩, ⟨45, true, (150567/500000)⟩, ⟨13, true, (349319/1000000)⟩, ⟨25, true, (326439/1000000)⟩, ⟨289, true, (11134/15625)⟩, ⟨35, true, (28601/40000)⟩, ⟨139, true, (196223/1000000)⟩, ⟨18, true, (128789/500000)⟩, ⟨58, true, (451057/1000000)⟩, ⟨48, true, (128759/500000)⟩, ⟨37, true, (85323/250000)⟩, ⟨27, true, (140439/1000000)⟩, ⟨579, true, (123433/1000000)⟩, ⟨127, true, (47621/250000)⟩, ⟨689, true, (364601/1000000)⟩, ⟨16, true, (163319/1000000)⟩, ⟨56, true, (45597/125000)⟩, ⟨457, true, (57567/500000)⟩, ⟨179, true, (2879/25000)⟩, ⟨146, true, (374429/1000000)⟩, ⟨389, true, (163691/500000)⟩, ⟨235, true, (199227/500000)⟩, ⟨34, true, (41679/100000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 36, 40, 41, 42, 43, 45, 50, 54, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 12, [6, 8, 83, 19, 51], ⟨129, true, (117089/1000000)⟩⟩, ⟨.polynomial 13, [14, 62, 20, 70, 41], ⟨279, true, (31581/200000)⟩⟩, ⟨.polynomial 15, [81, 89, 36, 93, 80, 19, 60], ⟨126, true, (141273/1000000)⟩⟩, ⟨.polynomial 68, [5, 85, 71, 92, 15, 34, 48], ⟨46, true, (185847/1000000)⟩⟩, ⟨.polynomial 18, [65, 40, 39, 81, 73, 15, 48], ⟨378, true, (70989/500000)⟩⟩, ⟨.polynomial 19, [80, 94, 21, 86, 25, 83, 63], ⟨256, true, (32111/250000)⟩⟩, ⟨.polynomial 20, [43, 83, 81, 32, 22, 20, 63], ⟨247, true, (83021/500000)⟩⟩, ⟨.polynomial 69, [81, 83, 41, 87, 78, 19, 50], ⟨346, true, (1129/8000)⟩⟩]
def state33 : List Endpoint := [⟨346, true, (1129/8000)⟩, ⟨247, true, (83021/500000)⟩, ⟨256, true, (32111/250000)⟩, ⟨378, true, (70989/500000)⟩, ⟨46, true, (185847/1000000)⟩, ⟨126, true, (141273/1000000)⟩, ⟨279, true, (31581/200000)⟩, ⟨129, true, (117089/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [16, 89, 27, 79, 7, 78, 51], ⟨369, true, (127217/1000000)⟩⟩, ⟨.polynomial 70, [21, 36, 9, 86, 28, 41, 56], ⟨578, true, (19709/125000)⟩⟩, ⟨.polynomial 77, [27, 39, 31, 92, 93, 80, 64], ⟨168, true, (46607/250000)⟩⟩, ⟨.polynomial 26, [31, 44, 18, 80, 28, 38, 52], ⟨79, true, (39501/250000)⟩⟩, ⟨.polynomial 28, [99, 8, 4], ⟨34, true, (104993/250000)⟩⟩, ⟨.polynomial 30, [94, 91, 5], ⟨234, true, (2617/8000)⟩⟩, ⟨.polynomial 31, [95, 8, 17], ⟨235, true, (797/2000)⟩⟩, ⟨.polynomial 32, [96, 12, 86], ⟨123, true, (327273/1000000)⟩⟩]
def state34 : List Endpoint := [⟨123, true, (327273/1000000)⟩, ⟨235, true, (797/2000)⟩, ⟨234, true, (2617/8000)⟩, ⟨34, true, (104993/250000)⟩, ⟨79, true, (39501/250000)⟩, ⟨168, true, (46607/250000)⟩, ⟨578, true, (19709/125000)⟩, ⟨369, true, (127217/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 33, [97, 21, 7], ⟨239, true, (380409/1000000)⟩⟩, ⟨.polynomial 72, [10, 15, 82], ⟨249, true, (416947/1000000)⟩⟩, ⟨.polynomial 36, [95, 16, 45], ⟨259, true, (187169/500000)⟩⟩, ⟨.polynomial 73, [16, 95, 8], ⟨128, true, (420701/1000000)⟩⟩, ⟨.polynomial 37, [21, 89, 47], ⟨359, true, (75379/200000)⟩⟩, ⟨.polynomial 38, [16, 90, 82], ⟨389, true, (163989/500000)⟩⟩, ⟨.polynomial 74, [86, 12, 84], ⟨158, true, (42959/125000)⟩⟩, ⟨.polynomial 39, [4, 83], ⟨59, true, (8637/62500)⟩⟩]
def state35 : List Endpoint := [⟨59, true, (8637/62500)⟩, ⟨158, true, (42959/125000)⟩, ⟨389, true, (163989/500000)⟩, ⟨359, true, (75379/200000)⟩, ⟨128, true, (420701/1000000)⟩, ⟨259, true, (187169/500000)⟩, ⟨249, true, (416947/1000000)⟩, ⟨239, true, (380409/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [49, 79], ⟨78, true, (182383/1000000)⟩⟩, ⟨.polynomial 42, [4, 65], ⟨589, true, (139787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [86, 103, 110, 52, 13, 12, 101], ⟨347, true, (49063/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [87, 104, 111, 53, 47, 12], ⟨357, true, (160469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 105, 112, 54, 52, 40, 96], ⟨478, true, (153633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 105, 111, 118, 45, 31, 97], ⟨456, true, (15129/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 101, 60, 117, 53, 34, 7], ⟨568, true, (100197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 102, 61, 118, 19, 100, 64], ⟨679, true, (105343/1000000)⟩⟩]
def state36 : List Endpoint := [⟨679, true, (105343/1000000)⟩, ⟨568, true, (100197/500000)⟩, ⟨456, true, (15129/100000)⟩, ⟨478, true, (153633/1000000)⟩, ⟨357, true, (160469/1000000)⟩, ⟨347, true, (49063/250000)⟩, ⟨589, true, (139787/1000000)⟩, ⟨78, true, (182383/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 102, 114, 119, 47, 106, 42], ⟨146, true, (47011/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 103, 115, 120, 116, 54, 41], ⟨169, true, (38449/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [87, 99, 22, 119, 123, 112, 39], ⟨267, true, (50293/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 25, 10, 119, 118, 98, 43], ⟨179, true, (7199/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [87, 97, 24, 11, 52, 104, 103], ⟨457, true, (57579/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [87, 29, 115, 118, 55, 57, 53], ⟨56, true, (365057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [88, 30, 116, 119, 128, 55, 53], ⟨16, true, (3279/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [89, 31, 117, 120, 116, 11, 2], ⟨567, true, (105667/1000000)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (105667/1000000)⟩, ⟨16, true, (3279/20000)⟩, ⟨56, true, (365057/1000000)⟩, ⟨457, true, (57579/500000)⟩, ⟨179, true, (7199/62500)⟩, ⟨267, true, (50293/500000)⟩, ⟨169, true, (38449/250000)⟩, ⟨146, true, (47011/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨567, true, (105667/1000000)⟩, ⟨16, true, (3279/20000)⟩, ⟨56, true, (365057/1000000)⟩, ⟨457, true, (57579/500000)⟩, ⟨179, true, (7199/62500)⟩, ⟨267, true, (50293/500000)⟩, ⟨169, true, (38449/250000)⟩, ⟨146, true, (47011/125000)⟩, ⟨679, true, (105343/1000000)⟩, ⟨568, true, (100197/500000)⟩, ⟨456, true, (15129/100000)⟩, ⟨478, true, (153633/1000000)⟩, ⟨347, true, (49063/250000)⟩, ⟨589, true, (139787/1000000)⟩, ⟨59, true, (8637/62500)⟩, ⟨389, true, (163989/500000)⟩, ⟨128, true, (420701/1000000)⟩, ⟨249, true, (416947/1000000)⟩, ⟨239, true, (380409/1000000)⟩, ⟨123, true, (327273/1000000)⟩, ⟨235, true, (797/2000)⟩, ⟨34, true, (104993/250000)⟩, ⟨578, true, (19709/125000)⟩, ⟨369, true, (127217/1000000)⟩, ⟨247, true, (83021/500000)⟩, ⟨256, true, (32111/250000)⟩, ⟨378, true, (70989/500000)⟩, ⟨126, true, (141273/1000000)⟩, ⟨129, true, (117089/1000000)⟩, ⟨356, true, (5533/31250)⟩, ⟨189, true, (7529/25000)⟩, ⟨569, true, (167167/500000)⟩, ⟨148, true, (21157/62500)⟩, ⟨248, true, (349227/1000000)⟩, ⟨13, true, (349319/1000000)⟩, ⟨25, true, (326439/1000000)⟩, ⟨289, true, (11134/15625)⟩, ⟨35, true, (28601/40000)⟩, ⟨18, true, (128789/500000)⟩, ⟨127, true, (47621/250000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 22, 23, 24, 25, 27, 30, 31, 33, 34, 35, 37, 39, 43, 48, 49, 50, 52, 57, 58, 59, 60, 62, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [51, 73, 27, 83, 33, 75, 32], ⟨468, true, (81927/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [52, 74, 28, 84, 37, 16, 31], ⟨689, true, (91253/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [52, 1, 80, 82, 19, 38], ⟨269, true, (160499/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 69, 42, 82, 83, 13, 10], ⟨467, true, (138583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 71, 75, 16, 77, 11, 10], ⟨167, true, (34903/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [47, 68, 76, 31, 39, 43, 90], ⟨17, true, (153821/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [48, 69, 77, 32, 25, 22, 34], ⟨127, true, (38267/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [49, 70, 78, 33, 25, 43], ⟨279, true, (157941/1000000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (157941/1000000)⟩, ⟨127, true, (38267/200000)⟩, ⟨17, true, (153821/1000000)⟩, ⟨167, true, (34903/250000)⟩, ⟨467, true, (138583/1000000)⟩, ⟨269, true, (160499/1000000)⟩, ⟨689, true, (91253/250000)⟩, ⟨468, true, (81927/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 3, 4, 76, 77, 73, 39], ⟨579, true, (30901/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [50, 73, 31, 75, 44, 101, 99], ⟨27, true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 74, 32, 76, 47, 44, 98], ⟨37, true, (341857/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [52, 75, 33, 77, 40, 84, 83], ⟨367, true, (20503/200000)⟩⟩, ⟨.polynomial 44, [45, 73], ⟨48, true, (259281/1000000)⟩⟩, ⟨.polynomial 45, [50, 70], ⟨58, true, (56389/125000)⟩⟩, ⟨.polynomial 46, [48, 71], ⟨18, true, (1621/6250)⟩⟩, ⟨.polynomial 47, [45, 57], ⟨139, true, (19637/100000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (19637/100000)⟩, ⟨18, true, (1621/6250)⟩, ⟨58, true, (56389/125000)⟩, ⟨48, true, (259281/1000000)⟩, ⟨367, true, (20503/200000)⟩, ⟨37, true, (341857/1000000)⟩, ⟨27, true, (140483/1000000)⟩, ⟨579, true, (30901/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 48, [4, 16], ⟨35, true, (89379/125000)⟩⟩, ⟨.polynomial 49, [22, 25], ⟨289, true, (712779/1000000)⟩⟩, ⟨.polynomial 50, [8, 104, 97], ⟨25, true, (326483/1000000)⟩⟩, ⟨.polynomial 52, [108, 20, 92], ⟨13, true, (6999/20000)⟩⟩, ⟨.polynomial 53, [107, 106, 23], ⟨45, true, (150579/500000)⟩⟩, ⟨.polynomial 54, [108, 15, 89], ⟨14, true, (339821/1000000)⟩⟩, ⟨.polynomial 55, [105, 27, 10], ⟨237, true, (296101/1000000)⟩⟩, ⟨.polynomial 75, [106, 20, 46], ⟨239, true, (95179/250000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (95179/250000)⟩, ⟨237, true, (296101/1000000)⟩, ⟨14, true, (339821/1000000)⟩, ⟨45, true, (150579/500000)⟩, ⟨13, true, (6999/20000)⟩, ⟨25, true, (326483/1000000)⟩, ⟨289, true, (712779/1000000)⟩, ⟨35, true, (89379/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 56, [104, 102, 23], ⟨248, true, (174927/500000)⟩⟩, ⟨.polynomial 76, [49, 17, 92], ⟨249, true, (416983/1000000)⟩⟩, ⟨.polynomial 57, [51, 104, 35], ⟨258, true, (210919/500000)⟩⟩, ⟨.polynomial 60, [95, 38, 91], ⟨148, true, (339633/1000000)⟩⟩, ⟨.polynomial 62, [28, 19, 36], ⟨569, true, (167307/500000)⟩⟩, ⟨.polynomial 63, [93, 33, 92], ⟨189, true, (4706/15625)⟩⟩, ⟨.polynomial 64, [13, 115, 10, 44, 86], ⟨15, true, (13881/100000)⟩⟩, ⟨.polynomial 2, [123, 13, 121, 59, 76], ⟨29, true, (23941/200000)⟩⟩]
def state41 : List Endpoint := [⟨29, true, (23941/200000)⟩, ⟨15, true, (13881/100000)⟩, ⟨189, true, (4706/15625)⟩, ⟨569, true, (167307/500000)⟩, ⟨148, true, (339633/1000000)⟩, ⟨258, true, (210919/500000)⟩, ⟨249, true, (416983/1000000)⟩, ⟨248, true, (174927/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨29, true, (23941/200000)⟩, ⟨15, true, (13881/100000)⟩, ⟨189, true, (4706/15625)⟩, ⟨569, true, (167307/500000)⟩, ⟨148, true, (339633/1000000)⟩, ⟨258, true, (210919/500000)⟩, ⟨249, true, (416983/1000000)⟩, ⟨248, true, (174927/500000)⟩, ⟨239, true, (95179/250000)⟩, ⟨237, true, (296101/1000000)⟩, ⟨14, true, (339821/1000000)⟩, ⟨45, true, (150579/500000)⟩, ⟨13, true, (6999/20000)⟩, ⟨25, true, (326483/1000000)⟩, ⟨289, true, (712779/1000000)⟩, ⟨35, true, (89379/125000)⟩, ⟨139, true, (19637/100000)⟩, ⟨18, true, (1621/6250)⟩, ⟨58, true, (56389/125000)⟩, ⟨48, true, (259281/1000000)⟩, ⟨367, true, (20503/200000)⟩, ⟨37, true, (341857/1000000)⟩, ⟨27, true, (140483/1000000)⟩, ⟨579, true, (30901/250000)⟩, ⟨127, true, (38267/200000)⟩, ⟨689, true, (91253/250000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨16, true, (3279/20000)⟩, ⟨56, true, (365057/1000000)⟩, ⟨457, true, (57579/500000)⟩, ⟨179, true, (7199/62500)⟩, ⟨146, true, (47011/125000)⟩, ⟨589, true, (139787/1000000)⟩, ⟨389, true, (163989/500000)⟩, ⟨235, true, (797/2000)⟩, ⟨34, true, (104993/250000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (267641099713/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 30, 32, 33, 34, 35, 36, 39, 45, 47, 52, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 3, [76, 14, 6, 74, 46], ⟨269, true, (160533/1000000)⟩⟩, ⟨.polynomial 4, [16, 72, 85, 74, 57], ⟨358, true, (61283/500000)⟩⟩, ⟨.polynomial 7, [17, 71, 87, 72, 56], ⟨356, true, (177057/1000000)⟩⟩, ⟨.polynomial 66, [16, 76, 14, 37, 58], ⟨245, true, (91741/500000)⟩⟩, ⟨.polynomial 8, [19, 79, 86, 38, 62], ⟨357, true, (16047/100000)⟩⟩, ⟨.polynomial 67, [12, 37, 19, 71, 48], ⟨489, true, (139833/1000000)⟩⟩, ⟨.polynomial 12, [6, 8, 87, 20, 55], ⟨129, true, (23431/200000)⟩⟩, ⟨.polynomial 13, [15, 66, 21, 74, 45], ⟨279, true, (31603/200000)⟩⟩]
def state42 : List Endpoint := [⟨279, true, (31603/200000)⟩, ⟨129, true, (23431/200000)⟩, ⟨489, true, (139833/1000000)⟩, ⟨357, true, (16047/100000)⟩, ⟨245, true, (91741/500000)⟩, ⟨356, true, (177057/1000000)⟩, ⟨358, true, (61283/500000)⟩, ⟨269, true, (160533/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 15, [85, 93, 39, 97, 84, 20, 64], ⟨126, true, (141531/1000000)⟩⟩, ⟨.polynomial 68, [5, 89, 75, 96, 16, 37, 52], ⟨46, true, (186247/1000000)⟩⟩, ⟨.polynomial 18, [69, 44, 43, 85, 77, 15, 52], ⟨378, true, (28419/200000)⟩⟩, ⟨.polynomial 19, [84, 98, 22, 90, 26, 87, 67], ⟨256, true, (2007/15625)⟩⟩, ⟨.polynomial 20, [47, 87, 85, 34, 23, 21, 67], ⟨247, true, (166429/1000000)⟩⟩, ⟨.polynomial 69, [85, 87, 44, 91, 82, 20, 54], ⟨346, true, (70691/500000)⟩⟩, ⟨.polynomial 23, [16, 93, 28, 83, 7, 82, 55], ⟨369, true, (509/4000)⟩⟩, ⟨.polynomial 70, [22, 38, 9, 90, 29, 44, 60], ⟨578, true, (157907/1000000)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (157907/1000000)⟩, ⟨369, true, (509/4000)⟩, ⟨346, true, (70691/500000)⟩, ⟨247, true, (166429/1000000)⟩, ⟨256, true, (2007/15625)⟩, ⟨378, true, (28419/200000)⟩, ⟨46, true, (186247/1000000)⟩, ⟨126, true, (141531/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [28, 41, 32, 96, 97, 84, 68], ⟨168, true, (11681/62500)⟩⟩, ⟨.polynomial 26, [32, 47, 18, 84, 29, 40, 56], ⟨79, true, (19777/125000)⟩⟩, ⟨.polynomial 28, [103, 8, 4], ⟨34, true, (420629/1000000)⟩⟩, ⟨.polynomial 30, [98, 95, 5], ⟨234, true, (163691/500000)⟩⟩, ⟨.polynomial 31, [99, 8, 17], ⟨235, true, (79701/200000)⟩⟩, ⟨.polynomial 32, [100, 12, 90], ⟨123, true, (327531/1000000)⟩⟩, ⟨.polynomial 33, [101, 21, 7], ⟨239, true, (380783/1000000)⟩⟩, ⟨.polynomial 72, [10, 15, 86], ⟨249, true, (104361/250000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (104361/250000)⟩, ⟨239, true, (380783/1000000)⟩, ⟨123, true, (327531/1000000)⟩, ⟨235, true, (79701/200000)⟩, ⟨234, true, (163691/500000)⟩, ⟨34, true, (420629/1000000)⟩, ⟨79, true, (19777/125000)⟩, ⟨168, true, (11681/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [99, 16, 47], ⟨259, true, (374619/1000000)⟩⟩, ⟨.polynomial 73, [16, 99, 8], ⟨128, true, (421427/1000000)⟩⟩, ⟨.polynomial 37, [21, 93, 49], ⟨359, true, (188537/500000)⟩⟩, ⟨.polynomial 38, [16, 94, 86], ⟨389, true, (65619/200000)⟩⟩, ⟨.polynomial 74, [90, 12, 88], ⟨158, true, (343907/1000000)⟩⟩, ⟨.polynomial 39, [4, 87], ⟨59, true, (17287/125000)⟩⟩, ⟨.polynomial 40, [51, 83], ⟨78, true, (36537/200000)⟩⟩, ⟨.polynomial 42, [4, 69], ⟨589, true, (69927/500000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (69927/500000)⟩, ⟨78, true, (36537/200000)⟩, ⟨59, true, (17287/125000)⟩, ⟨158, true, (343907/1000000)⟩, ⟨389, true, (65619/200000)⟩, ⟨359, true, (188537/500000)⟩, ⟨128, true, (421427/1000000)⟩, ⟨259, true, (374619/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [90, 107, 114, 54, 13, 12, 105], ⟨347, true, (6137/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 108, 115, 55, 48, 12], ⟨357, true, (160471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [92, 109, 116, 56, 53, 41, 100], ⟨478, true, (153977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [92, 109, 115, 122, 46, 31, 101], ⟨456, true, (151301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [90, 105, 63, 121, 54, 34, 7], ⟨568, true, (40087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 106, 64, 122, 19, 104, 67], ⟨679, true, (3293/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 106, 118, 123, 48, 110, 42], ⟨146, true, (11781/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 107, 119, 124, 120, 55, 41], ⟨169, true, (15383/100000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (15383/100000)⟩, ⟨146, true, (11781/31250)⟩, ⟨679, true, (3293/31250)⟩, ⟨568, true, (40087/200000)⟩, ⟨456, true, (151301/1000000)⟩, ⟨478, true, (153977/1000000)⟩, ⟨357, true, (160471/1000000)⟩, ⟨347, true, (6137/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨169, true, (15383/100000)⟩, ⟨146, true, (11781/31250)⟩, ⟨679, true, (3293/31250)⟩, ⟨568, true, (40087/200000)⟩, ⟨456, true, (151301/1000000)⟩, ⟨478, true, (153977/1000000)⟩, ⟨357, true, (160471/1000000)⟩, ⟨347, true, (6137/31250)⟩, ⟨589, true, (69927/500000)⟩, ⟨78, true, (36537/200000)⟩, ⟨59, true, (17287/125000)⟩, ⟨389, true, (65619/200000)⟩, ⟨128, true, (421427/1000000)⟩, ⟨249, true, (104361/250000)⟩, ⟨239, true, (380783/1000000)⟩, ⟨123, true, (327531/1000000)⟩, ⟨235, true, (79701/200000)⟩, ⟨34, true, (420629/1000000)⟩, ⟨79, true, (19777/125000)⟩, ⟨578, true, (157907/1000000)⟩, ⟨369, true, (509/4000)⟩, ⟨346, true, (70691/500000)⟩, ⟨247, true, (166429/1000000)⟩, ⟨256, true, (2007/15625)⟩, ⟨378, true, (28419/200000)⟩, ⟨126, true, (141531/1000000)⟩, ⟨129, true, (23431/200000)⟩, ⟨358, true, (61283/500000)⟩, ⟨269, true, (160533/1000000)⟩, ⟨189, true, (4706/15625)⟩, ⟨569, true, (167307/500000)⟩, ⟨148, true, (339633/1000000)⟩, ⟨248, true, (174927/500000)⟩, ⟨14, true, (339821/1000000)⟩, ⟨45, true, (150579/500000)⟩, ⟨13, true, (6999/20000)⟩, ⟨25, true, (326483/1000000)⟩, ⟨289, true, (712779/1000000)⟩, ⟨35, true, (89379/125000)⟩, ⟨18, true, (1621/6250)⟩, ⟨367, true, (20503/200000)⟩, ⟨127, true, (38267/200000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 38, 39, 42, 43, 44, 47, 50, 51, 52, 53, 54, 55, 57, 60, 64, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [58, 70, 18, 89, 93, 82, 28], ⟨267, true, (161/1600)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 20, 10, 89, 88, 69, 30], ⟨179, true, (57593/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [58, 68, 20, 11, 36, 75, 74], ⟨457, true, (2879/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 24, 85, 88, 39, 41, 37], ⟨56, true, (365093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 25, 86, 89, 98, 39, 37], ⟨16, true, (164199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [59, 81, 30, 90, 37, 82, 36], ⟨468, true, (164101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 82, 31, 91, 43, 17, 35], ⟨689, true, (365091/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [60, 1, 87, 89, 20, 44], ⟨269, true, (80299/500000)⟩⟩]
def state47 : List Endpoint := [⟨269, true, (80299/500000)⟩, ⟨689, true, (365091/1000000)⟩, ⟨468, true, (164101/1000000)⟩, ⟨16, true, (164199/1000000)⟩, ⟨56, true, (365093/1000000)⟩, ⟨457, true, (2879/25000)⟩, ⟨179, true, (57593/500000)⟩, ⟨267, true, (161/1600)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 77, 49, 89, 90, 12, 9], ⟨467, true, (138749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 79, 83, 16, 85, 10, 9], ⟨167, true, (34933/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [55, 76, 84, 34, 45, 49, 97], ⟨17, true, (15417/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [56, 77, 85, 35, 26, 23, 37], ⟨127, true, (47881/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [57, 78, 86, 36, 26, 49], ⟨279, true, (6321/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [56, 3, 4, 84, 85, 81, 43], ⟨579, true, (3091/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [58, 81, 33, 83, 50, 108, 106], ⟨27, true, (17561/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [59, 82, 34, 84, 53, 50, 105], ⟨37, true, (341999/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (341999/1000000)⟩, ⟨27, true, (17561/125000)⟩, ⟨579, true, (3091/25000)⟩, ⟨279, true, (6321/40000)⟩, ⟨127, true, (47881/250000)⟩, ⟨17, true, (15417/100000)⟩, ⟨167, true, (34933/250000)⟩, ⟨467, true, (138749/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 44, [48, 80], ⟨48, true, (129873/500000)⟩⟩, ⟨.polynomial 45, [55, 77], ⟨58, true, (112779/250000)⟩⟩, ⟨.polynomial 46, [53, 78], ⟨18, true, (259829/1000000)⟩⟩, ⟨.polynomial 47, [48, 64], ⟨139, true, (39277/200000)⟩⟩, ⟨.polynomial 49, [19, 22], ⟨289, true, (712851/1000000)⟩⟩, ⟨.polynomial 50, [6, 109, 102], ⟨25, true, (40811/125000)⟩⟩, ⟨.polynomial 52, [113, 17, 98], ⟨13, true, (350199/1000000)⟩⟩, ⟨.polynomial 53, [112, 111, 20], ⟨45, true, (7529/25000)⟩⟩]
def state49 : List Endpoint := [⟨45, true, (7529/25000)⟩, ⟨13, true, (350199/1000000)⟩, ⟨25, true, (40811/125000)⟩, ⟨289, true, (712851/1000000)⟩, ⟨139, true, (39277/200000)⟩, ⟨18, true, (259829/1000000)⟩, ⟨58, true, (112779/250000)⟩, ⟨48, true, (129873/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [113, 13, 95], ⟨14, true, (34017/100000)⟩⟩, ⟨.polynomial 55, [110, 24, 65], ⟨237, true, (14807/50000)⟩⟩, ⟨.polynomial 75, [111, 18, 46], ⟨239, true, (23803/62500)⟩⟩, ⟨.polynomial 56, [109, 107, 21], ⟨248, true, (350101/1000000)⟩⟩, ⟨.polynomial 76, [50, 15, 98], ⟨249, true, (208727/500000)⟩⟩, ⟨.polynomial 57, [52, 109, 32], ⟨258, true, (421883/1000000)⟩⟩, ⟨.polynomial 78, [36, 104, 16], ⟨359, true, (377111/1000000)⟩⟩, ⟨.polynomial 60, [102, 36, 98], ⟨148, true, (339977/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (339977/1000000)⟩, ⟨359, true, (377111/1000000)⟩, ⟨258, true, (421883/1000000)⟩, ⟨249, true, (208727/500000)⟩, ⟨248, true, (350101/1000000)⟩, ⟨239, true, (23803/62500)⟩, ⟨237, true, (14807/50000)⟩, ⟨14, true, (34017/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨148, true, (339977/1000000)⟩, ⟨359, true, (377111/1000000)⟩, ⟨258, true, (421883/1000000)⟩, ⟨249, true, (208727/500000)⟩, ⟨248, true, (350101/1000000)⟩, ⟨239, true, (23803/62500)⟩, ⟨237, true, (14807/50000)⟩, ⟨14, true, (34017/100000)⟩, ⟨45, true, (7529/25000)⟩, ⟨13, true, (350199/1000000)⟩, ⟨25, true, (40811/125000)⟩, ⟨289, true, (712851/1000000)⟩, ⟨139, true, (39277/200000)⟩, ⟨18, true, (259829/1000000)⟩, ⟨58, true, (112779/250000)⟩, ⟨48, true, (129873/500000)⟩, ⟨37, true, (341999/1000000)⟩, ⟨27, true, (17561/125000)⟩, ⟨579, true, (3091/25000)⟩, ⟨127, true, (47881/250000)⟩, ⟨689, true, (365091/1000000)⟩, ⟨16, true, (164199/1000000)⟩, ⟨56, true, (365093/1000000)⟩, ⟨457, true, (2879/25000)⟩, ⟨179, true, (57593/500000)⟩, ⟨146, true, (11781/31250)⟩, ⟨679, true, (3293/31250)⟩, ⟨357, true, (160471/1000000)⟩, ⟨589, true, (69927/500000)⟩, ⟨59, true, (17287/125000)⟩, ⟨389, true, (65619/200000)⟩, ⟨235, true, (79701/200000)⟩, ⟨34, true, (420629/1000000)⟩, ⟨256, true, (2007/15625)⟩, ⟨129, true, (23431/200000)⟩, ⟨358, true, (61283/500000)⟩, ⟨35, true, (89379/125000)⟩, ⟨367, true, (20503/200000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨58, false, (436318534007/500000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 25, 27, 28, 29, 30, 33, 34, 38, 40, 42, 43, 48, 49, 55, 58, 59, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [38, 18, 26], ⟨569, true, (334683/1000000)⟩⟩, ⟨.polynomial 63, [64, 25, 63], ⟨189, true, (150593/500000)⟩⟩, ⟨.polynomial 64, [38, 85, 11, 31, 57], ⟨15, true, (27779/200000)⟩⟩, ⟨.polynomial 2, [93, 14, 91, 37, 47], ⟨29, true, (23947/200000)⟩⟩, ⟨.polynomial 3, [82, 15, 7, 80, 53], ⟨269, true, (16061/100000)⟩⟩, ⟨.polynomial 66, [15, 80, 13, 36, 63], ⟨245, true, (36697/200000)⟩⟩, ⟨.polynomial 67, [10, 34, 17, 75, 52], ⟨489, true, (139911/1000000)⟩⟩, ⟨.polynomial 12, [3, 5, 90, 18, 59], ⟨129, true, (58587/500000)⟩⟩]
def state51 : List Endpoint := [⟨129, true, (58587/500000)⟩, ⟨489, true, (139911/1000000)⟩, ⟨245, true, (36697/200000)⟩, ⟨269, true, (16061/100000)⟩, ⟨29, true, (23947/200000)⟩, ⟨15, true, (27779/200000)⟩, ⟨189, true, (150593/500000)⟩, ⟨569, true, (334683/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [13, 70, 19, 78, 49], ⟨279, true, (39511/250000)⟩⟩, ⟨.polynomial 15, [88, 96, 34, 100, 87, 18, 68], ⟨126, true, (7083/50000)⟩⟩, ⟨.polynomial 68, [4, 92, 79, 99, 14, 32, 56], ⟨46, true, (186373/1000000)⟩⟩, ⟨.polynomial 18, [73, 42, 41, 88, 81, 13, 56], ⟨378, true, (35529/250000)⟩⟩, ⟨.polynomial 20, [44, 89, 87, 29, 20, 18, 70], ⟨247, true, (166513/1000000)⟩⟩, ⟨.polynomial 69, [87, 89, 38, 93, 85, 17, 57], ⟨346, true, (141511/1000000)⟩⟩, ⟨.polynomial 23, [12, 95, 25, 86, 6, 85, 58], ⟨369, true, (127261/1000000)⟩⟩, ⟨.polynomial 70, [19, 33, 8, 92, 26, 38, 63], ⟨578, true, (6319/40000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (6319/40000)⟩, ⟨369, true, (127261/1000000)⟩, ⟨346, true, (141511/1000000)⟩, ⟨247, true, (166513/1000000)⟩, ⟨378, true, (35529/250000)⟩, ⟨46, true, (186373/1000000)⟩, ⟨126, true, (7083/50000)⟩, ⟨279, true, (39511/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [25, 36, 28, 98, 99, 87, 71], ⟨168, true, (187041/1000000)⟩⟩, ⟨.polynomial 26, [53, 41, 14, 87, 26, 35, 59], ⟨79, true, (39569/250000)⟩⟩, ⟨.polynomial 28, [105, 7, 4], ⟨34, true, (105221/250000)⟩⟩, ⟨.polynomial 30, [100, 97, 5], ⟨234, true, (327511/1000000)⟩⟩, ⟨.polynomial 32, [101, 10, 92], ⟨123, true, (16383/50000)⟩⟩, ⟨.polynomial 33, [102, 16, 6], ⟨239, true, (380871/1000000)⟩⟩, ⟨.polynomial 72, [9, 13, 88], ⟨249, true, (417557/1000000)⟩⟩, ⟨.polynomial 36, [100, 14, 41], ⟨259, true, (93671/250000)⟩⟩]
def state53 : List Endpoint := [⟨259, true, (93671/250000)⟩, ⟨249, true, (417557/1000000)⟩, ⟨239, true, (380871/1000000)⟩, ⟨123, true, (16383/50000)⟩, ⟨234, true, (327511/1000000)⟩, ⟨34, true, (105221/250000)⟩, ⟨79, true, (39569/250000)⟩, ⟨168, true, (187041/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 73, [14, 100, 7], ⟨128, true, (421701/1000000)⟩⟩, ⟨.polynomial 38, [13, 95, 87], ⟨389, true, (82029/250000)⟩⟩, ⟨.polynomial 74, [91, 10, 89], ⟨158, true, (13759/40000)⟩⟩, ⟨.polynomial 39, [3, 88], ⟨59, true, (1729/12500)⟩⟩, ⟨.polynomial 40, [44, 84], ⟨78, true, (182761/1000000)⟩⟩, ⟨.polynomial 42, [30, 70], ⟨589, true, (139867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [91, 107, 114, 47, 11, 10, 105], ⟨347, true, (196439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [92, 108, 115, 48, 46, 35, 100], ⟨478, true, (963/6250)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (963/6250)⟩, ⟨347, true, (196439/1000000)⟩, ⟨589, true, (139867/1000000)⟩, ⟨78, true, (182761/1000000)⟩, ⟨59, true, (1729/12500)⟩, ⟨158, true, (13759/40000)⟩, ⟨389, true, (82029/250000)⟩, ⟨128, true, (421701/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [92, 108, 114, 121, 40, 26, 101], ⟨456, true, (75651/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [90, 105, 54, 120, 47, 68, 6], ⟨568, true, (100223/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [91, 106, 55, 121, 16, 104, 58], ⟨679, true, (21077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [91, 106, 117, 122, 42, 109, 35], ⟨146, true, (37727/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 107, 118, 123, 119, 48, 34], ⟨169, true, (153833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [91, 103, 19, 122, 126, 115, 32], ⟨267, true, (100633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 22, 9, 122, 121, 102, 36], ⟨179, true, (115187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [91, 101, 21, 10, 47, 108, 107], ⟨457, true, (115161/1000000)⟩⟩]
def state55 : List Endpoint := [⟨457, true, (115161/1000000)⟩, ⟨179, true, (115187/1000000)⟩, ⟨267, true, (100633/1000000)⟩, ⟨169, true, (153833/1000000)⟩, ⟨146, true, (37727/100000)⟩, ⟨679, true, (21077/200000)⟩, ⟨568, true, (100223/500000)⟩, ⟨456, true, (75651/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨457, true, (115161/1000000)⟩, ⟨179, true, (115187/1000000)⟩, ⟨267, true, (100633/1000000)⟩, ⟨169, true, (153833/1000000)⟩, ⟨146, true, (37727/100000)⟩, ⟨679, true, (21077/200000)⟩, ⟨568, true, (100223/500000)⟩, ⟨456, true, (75651/500000)⟩, ⟨478, true, (963/6250)⟩, ⟨347, true, (196439/1000000)⟩, ⟨589, true, (139867/1000000)⟩, ⟨59, true, (1729/12500)⟩, ⟨389, true, (82029/250000)⟩, ⟨128, true, (421701/1000000)⟩, ⟨249, true, (417557/1000000)⟩, ⟨239, true, (380871/1000000)⟩, ⟨123, true, (16383/50000)⟩, ⟨34, true, (105221/250000)⟩, ⟨578, true, (6319/40000)⟩, ⟨369, true, (127261/1000000)⟩, ⟨346, true, (141511/1000000)⟩, ⟨247, true, (166513/1000000)⟩, ⟨378, true, (35529/250000)⟩, ⟨126, true, (7083/50000)⟩, ⟨129, true, (58587/500000)⟩, ⟨189, true, (150593/500000)⟩, ⟨569, true, (334683/1000000)⟩, ⟨148, true, (339977/1000000)⟩, ⟨248, true, (350101/1000000)⟩, ⟨14, true, (34017/100000)⟩, ⟨45, true, (7529/25000)⟩, ⟨13, true, (350199/1000000)⟩, ⟨25, true, (40811/125000)⟩, ⟨289, true, (712851/1000000)⟩, ⟨18, true, (259829/1000000)⟩, ⟨58, true, (112779/250000)⟩, ⟨127, true, (47881/250000)⟩, ⟨357, true, (160471/1000000)⟩, ⟨235, true, (79701/200000)⟩, ⟨256, true, (2007/15625)⟩, ⟨358, true, (61283/500000)⟩, ⟨35, true, (89379/125000)⟩, ⟨367, true, (20503/200000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 21, 24, 25, 26, 27, 28, 30, 32, 38, 39, 40, 44, 47, 48, 49, 50, 51, 53, 54, 59, 67, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 20, 82, 85, 32, 41, 30], ⟨56, true, (3651/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 21, 83, 86, 95, 32, 30], ⟨16, true, (41071/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [57, 78, 25, 87, 30, 79, 29], ⟨468, true, (20523/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [58, 79, 26, 88, 36, 15, 28], ⟨689, true, (365113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,9, true⟩, [58, 1, 84, 86, 18, 37], ⟨269, true, (10039/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 74, 41, 86, 87, 12, 9], ⟨467, true, (69397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 76, 80, 15, 82, 10, 9], ⟨167, true, (17471/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [53, 73, 81, 29, 38, 41, 94], ⟨17, true, (77137/500000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (77137/500000)⟩, ⟨167, true, (17471/125000)⟩, ⟨467, true, (69397/500000)⟩, ⟨269, true, (10039/62500)⟩, ⟨689, true, (365113/1000000)⟩, ⟨468, true, (20523/125000)⟩, ⟨16, true, (41071/250000)⟩, ⟨56, true, (3651/10000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [54, 74, 82, 30, 24, 21, 32], ⟨127, true, (38319/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 75, 83, 31, 24, 42], ⟨279, true, (4939/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [54, 3, 4, 81, 82, 78, 36], ⟨579, true, (123649/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 78, 29, 80, 43, 105, 103], ⟨27, true, (140489/1000000)⟩⟩, ⟨.polynomial 44, [40, 76], ⟨48, true, (25993/100000)⟩⟩, ⟨.polynomial 46, [44, 73], ⟨18, true, (130007/500000)⟩⟩, ⟨.polynomial 47, [39, 60], ⟨139, true, (196387/1000000)⟩⟩, ⟨.polynomial 49, [17, 20], ⟨289, true, (178217/250000)⟩⟩]
def state57 : List Endpoint := [⟨289, true, (178217/250000)⟩, ⟨139, true, (196387/1000000)⟩, ⟨18, true, (130007/500000)⟩, ⟨48, true, (25993/100000)⟩, ⟨27, true, (140489/1000000)⟩, ⟨579, true, (123649/1000000)⟩, ⟨279, true, (4939/31250)⟩, ⟨127, true, (38319/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 50, [4, 104, 97], ⟨25, true, (326489/1000000)⟩⟩, ⟨.polynomial 52, [108, 15, 93], ⟨13, true, (87571/250000)⟩⟩, ⟨.polynomial 53, [107, 106, 18], ⟨45, true, (301161/1000000)⟩⟩, ⟨.polynomial 54, [108, 11, 90], ⟨14, true, (170137/500000)⟩⟩, ⟨.polynomial 55, [105, 22, 62], ⟨237, true, (74037/250000)⟩⟩, ⟨.polynomial 75, [106, 16, 40], ⟨239, true, (76177/200000)⟩⟩, ⟨.polynomial 56, [104, 102, 19], ⟨248, true, (43773/125000)⟩⟩, ⟨.polynomial 76, [44, 13, 93], ⟨249, true, (417561/1000000)⟩⟩]
def state58 : List Endpoint := [⟨249, true, (417561/1000000)⟩, ⟨248, true, (43773/125000)⟩, ⟨239, true, (76177/200000)⟩, ⟨237, true, (74037/250000)⟩, ⟨14, true, (170137/500000)⟩, ⟨45, true, (301161/1000000)⟩, ⟨13, true, (87571/250000)⟩, ⟨25, true, (326489/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [63, 104, 30], ⟨258, true, (210947/500000)⟩⟩, ⟨.polynomial 78, [62, 99, 14], ⟨359, true, (2357/6250)⟩⟩, ⟨.polynomial 60, [97, 34, 93], ⟨148, true, (4251/12500)⟩⟩, ⟨.polynomial 62, [70, 16, 32], ⟨569, true, (334701/1000000)⟩⟩, ⟨.polynomial 63, [95, 29, 94], ⟨189, true, (301187/1000000)⟩⟩, ⟨.polynomial 64, [70, 116, 11, 40, 88], ⟨15, true, (3473/25000)⟩⟩, ⟨.polynomial 2, [124, 14, 122, 54, 79], ⟨29, true, (119743/1000000)⟩⟩, ⟨.polynomial 3, [113, 15, 7, 111, 85], ⟨269, true, (160627/1000000)⟩⟩]
def state59 : List Endpoint := [⟨269, true, (160627/1000000)⟩, ⟨29, true, (119743/1000000)⟩, ⟨15, true, (3473/25000)⟩, ⟨189, true, (301187/1000000)⟩, ⟨569, true, (334701/1000000)⟩, ⟨148, true, (4251/12500)⟩, ⟨359, true, (2357/6250)⟩, ⟨258, true, (210947/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨269, true, (160627/1000000)⟩, ⟨29, true, (119743/1000000)⟩, ⟨15, true, (3473/25000)⟩, ⟨189, true, (301187/1000000)⟩, ⟨569, true, (334701/1000000)⟩, ⟨148, true, (4251/12500)⟩, ⟨359, true, (2357/6250)⟩, ⟨258, true, (210947/500000)⟩, ⟨248, true, (43773/125000)⟩, ⟨239, true, (76177/200000)⟩, ⟨237, true, (74037/250000)⟩, ⟨14, true, (170137/500000)⟩, ⟨45, true, (301161/1000000)⟩, ⟨13, true, (87571/250000)⟩, ⟨25, true, (326489/1000000)⟩, ⟨289, true, (178217/250000)⟩, ⟨139, true, (196387/1000000)⟩, ⟨18, true, (130007/500000)⟩, ⟨48, true, (25993/100000)⟩, ⟨27, true, (140489/1000000)⟩, ⟨579, true, (123649/1000000)⟩, ⟨127, true, (38319/200000)⟩, ⟨689, true, (365113/1000000)⟩, ⟨16, true, (41071/250000)⟩, ⟨56, true, (3651/10000)⟩, ⟨457, true, (115161/1000000)⟩, ⟨179, true, (115187/1000000)⟩, ⟨146, true, (37727/100000)⟩, ⟨456, true, (75651/500000)⟩, ⟨589, true, (139867/1000000)⟩, ⟨389, true, (82029/250000)⟩, ⟨34, true, (105221/250000)⟩, ⟨58, true, (112779/250000)⟩, ⟨235, true, (79701/200000)⟩, ⟨256, true, (2007/15625)⟩, ⟨358, true, (61283/500000)⟩, ⟨35, true, (89379/125000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨89, false, (21838763523/25000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨35, false, (875539/1000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 28, 30, 31, 32, 33, 36, 39, 42, 44, 49, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [14, 73, 12, 33, 56], ⟨245, true, (91743/500000)⟩⟩, ⟨.polynomial 67, [9, 30, 16, 68, 46], ⟨489, true, (139933/1000000)⟩⟩, ⟨.polynomial 12, [3, 5, 83, 17, 53], ⟨129, true, (58589/500000)⟩⟩, ⟨.polynomial 13, [12, 63, 18, 71, 43], ⟨279, true, (39513/250000)⟩⟩, ⟨.polynomial 15, [81, 89, 31, 93, 80, 17, 61], ⟨126, true, (141701/1000000)⟩⟩, ⟨.polynomial 68, [4, 85, 72, 92, 13, 29, 50], ⟨46, true, (46603/250000)⟩⟩, ⟨.polynomial 18, [66, 39, 36, 81, 74, 13, 50], ⟨378, true, (3553/25000)⟩⟩, ⟨.polynomial 20, [38, 82, 80, 26, 19, 17, 63], ⟨247, true, (10409/62500)⟩⟩]
def state60 : List Endpoint := [⟨247, true, (10409/62500)⟩, ⟨378, true, (3553/25000)⟩, ⟨46, true, (46603/250000)⟩, ⟨126, true, (141701/1000000)⟩, ⟨279, true, (39513/250000)⟩, ⟨129, true, (58589/500000)⟩, ⟨489, true, (139933/1000000)⟩, ⟨245, true, (91743/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [80, 82, 35, 86, 78, 16, 51], ⟨346, true, (8847/62500)⟩⟩, ⟨.polynomial 23, [12, 88, 24, 79, 6, 78, 52], ⟨369, true, (127263/1000000)⟩⟩, ⟨.polynomial 70, [18, 30, 8, 85, 25, 35, 57], ⟨578, true, (39499/250000)⟩⟩, ⟨.polynomial 77, [24, 33, 27, 91, 92, 80, 64], ⟨168, true, (11693/62500)⟩⟩, ⟨.polynomial 26, [48, 38, 14, 80, 25, 32, 53], ⟨79, true, (31659/200000)⟩⟩, ⟨.polynomial 28, [98, 7, 4], ⟨34, true, (105241/250000)⟩⟩, ⟨.polynomial 30, [93, 90, 5], ⟨234, true, (5118/15625)⟩⟩, ⟨.polynomial 32, [94, 10, 85], ⟨123, true, (327701/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (327701/1000000)⟩, ⟨234, true, (5118/15625)⟩, ⟨34, true, (105241/250000)⟩, ⟨79, true, (31659/200000)⟩, ⟨168, true, (11693/62500)⟩, ⟨578, true, (39499/250000)⟩, ⟨369, true, (127263/1000000)⟩, ⟨346, true, (8847/62500)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 33, [95, 16, 6], ⟨239, true, (38089/100000)⟩⟩, ⟨.polynomial 36, [92, 13, 37], ⟨259, true, (374701/1000000)⟩⟩, ⟨.polynomial 73, [13, 92, 6], ⟨128, true, (421789/1000000)⟩⟩, ⟨.polynomial 38, [12, 87, 79], ⟨389, true, (8203/25000)⟩⟩, ⟨.polynomial 74, [83, 9, 81], ⟨158, true, (85999/250000)⟩⟩, ⟨.polynomial 39, [3, 80], ⟨59, true, (69163/500000)⟩⟩, ⟨.polynomial 42, [28, 62], ⟨589, true, (139871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [82, 98, 105, 42, 9, 8, 96], ⟨347, true, (196457/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (196457/1000000)⟩, ⟨589, true, (139871/1000000)⟩, ⟨59, true, (69163/500000)⟩, ⟨158, true, (85999/250000)⟩, ⟨389, true, (8203/25000)⟩, ⟨128, true, (421789/1000000)⟩, ⟨259, true, (374701/1000000)⟩, ⟨239, true, (38089/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 99, 106, 43, 42, 32, 91], ⟨478, true, (77059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 95, 48, 110, 57, 60, 4], ⟨568, true, (200449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 96, 49, 111, 13, 94, 52], ⟨679, true, (26347/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [81, 96, 107, 112, 38, 99, 32], ⟨146, true, (377353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 97, 108, 113, 109, 44, 31], ⟨169, true, (76917/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [81, 93, 16, 112, 116, 105, 29], ⟨267, true, (20127/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [80, 21, 106, 109, 44, 66, 42], ⟨56, true, (365103/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [81, 22, 107, 110, 119, 44, 42], ⟨16, true, (16431/100000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (16431/100000)⟩, ⟨56, true, (365103/1000000)⟩, ⟨267, true, (20127/200000)⟩, ⟨169, true, (76917/500000)⟩, ⟨146, true, (377353/1000000)⟩, ⟨679, true, (26347/250000)⟩, ⟨568, true, (200449/1000000)⟩, ⟨478, true, (77059/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨16, true, (16431/100000)⟩, ⟨56, true, (365103/1000000)⟩, ⟨267, true, (20127/200000)⟩, ⟨169, true, (76917/500000)⟩, ⟨146, true, (377353/1000000)⟩, ⟨679, true, (26347/250000)⟩, ⟨568, true, (200449/1000000)⟩, ⟨478, true, (77059/500000)⟩, ⟨347, true, (196457/1000000)⟩, ⟨589, true, (139871/1000000)⟩, ⟨59, true, (69163/500000)⟩, ⟨389, true, (8203/25000)⟩, ⟨128, true, (421789/1000000)⟩, ⟨239, true, (38089/100000)⟩, ⟨123, true, (327701/1000000)⟩, ⟨247, true, (10409/62500)⟩, ⟨378, true, (3553/25000)⟩, ⟨126, true, (141701/1000000)⟩, ⟨129, true, (58589/500000)⟩, ⟨245, true, (91743/500000)⟩, ⟨569, true, (334701/1000000)⟩, ⟨148, true, (4251/12500)⟩, ⟨248, true, (43773/125000)⟩, ⟨13, true, (87571/250000)⟩, ⟨289, true, (178217/250000)⟩, ⟨18, true, (130007/500000)⟩, ⟨27, true, (140489/1000000)⟩, ⟨127, true, (38319/200000)⟩, ⟨457, true, (115161/1000000)⟩, ⟨179, true, (115187/1000000)⟩, ⟨456, true, (75651/500000)⟩, ⟨235, true, (79701/200000)⟩, ⟨256, true, (2007/15625)⟩, ⟨35, true, (89379/125000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨135, false, (875539/1000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨259, false, (751559/1000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨248, false, (16362345361/25000000000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨39, false, (20686191541/25000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨28, false, (11909409667/25000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 24, 25, 27, 29, 31, 36, 37, 40, 45, 47, 49, 51, 53, 57, 58, 60, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [46, 65, 17, 74, 22, 66, 21], ⟨468, true, (16421/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 59, 28, 71, 72, 31, 5], ⟨467, true, (17351/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 61, 65, 10, 67, 6, 5], ⟨167, true, (139779/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [40, 58, 66, 19, 26, 28, 79], ⟨17, true, (154313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,1, true⟩, [41, 59, 67, 20, 18, 16, 22], ⟨127, true, (191617/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [42, 60, 68, 21, 18, 29], ⟨279, true, (158053/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 3, 4, 66, 67, 63, 26], ⟨579, true, (123651/1000000)⟩⟩, ⟨.polynomial 44, [29, 60], ⟨48, true, (259991/1000000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (259991/1000000)⟩, ⟨579, true, (123651/1000000)⟩, ⟨279, true, (158053/1000000)⟩, ⟨127, true, (191617/1000000)⟩, ⟨17, true, (154313/1000000)⟩, ⟨167, true, (139779/1000000)⟩, ⟨467, true, (17351/125000)⟩, ⟨468, true, (16421/100000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [31, 58], ⟨18, true, (260077/1000000)⟩⟩, ⟨.polynomial 49, [11, 14], ⟨289, true, (712873/1000000)⟩⟩, ⟨.polynomial 52, [90, 10, 75], ⟨13, true, (35031/100000)⟩⟩, ⟨.polynomial 54, [89, 7, 71], ⟨14, true, (340313/1000000)⟩⟩, ⟨.polynomial 56, [83, 81, 11], ⟨248, true, (35021/100000)⟩⟩, ⟨.polynomial 76, [28, 7, 72], ⟨249, true, (417597/1000000)⟩⟩, ⟨.polynomial 57, [46, 83, 20], ⟨258, true, (421897/1000000)⟩⟩, ⟨.polynomial 60, [75, 22, 71], ⟨148, true, (170059/500000)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (170059/500000)⟩, ⟨258, true, (421897/1000000)⟩, ⟨249, true, (417597/1000000)⟩, ⟨248, true, (35021/100000)⟩, ⟨14, true, (340313/1000000)⟩, ⟨13, true, (35031/100000)⟩, ⟨289, true, (712873/1000000)⟩, ⟨18, true, (260077/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [50, 9, 21], ⟨569, true, (167353/500000)⟩⟩, ⟨.polynomial 64, [50, 93, 6, 27, 66], ⟨15, true, (138927/1000000)⟩⟩, ⟨.polynomial 3, [89, 8, 4, 87, 63], ⟨269, true, (160633/1000000)⟩⟩, ⟨.polynomial 15, [91, 99, 23, 103, 90, 8, 71], ⟨126, true, (70857/500000)⟩⟩, ⟨.polynomial 68, [39, 95, 82, 102, 7, 21, 62], ⟨46, true, (7457/40000)⟩⟩, ⟨.polynomial 18, [76, 52, 32, 91, 84, 6, 62], ⟨378, true, (142121/1000000)⟩⟩, ⟨.polynomial 69, [89, 91, 26, 95, 87, 9, 62], ⟨346, true, (35391/250000)⟩⟩, ⟨.polynomial 26, [56, 52, 5, 86, 12, 16, 61], ⟨79, true, (158301/1000000)⟩⟩]
def state66 : List Endpoint := [⟨79, true, (158301/1000000)⟩, ⟨346, true, (35391/250000)⟩, ⟨378, true, (142121/1000000)⟩, ⟨46, true, (7457/40000)⟩, ⟨126, true, (70857/500000)⟩, ⟨269, true, (160633/1000000)⟩, ⟨15, true, (138927/1000000)⟩, ⟨569, true, (167353/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨79, true, (158301/1000000)⟩, ⟨346, true, (35391/250000)⟩, ⟨378, true, (142121/1000000)⟩, ⟨46, true, (7457/40000)⟩, ⟨126, true, (70857/500000)⟩, ⟨269, true, (160633/1000000)⟩, ⟨569, true, (167353/500000)⟩, ⟨148, true, (170059/500000)⟩, ⟨248, true, (35021/100000)⟩, ⟨14, true, (340313/1000000)⟩, ⟨13, true, (35031/100000)⟩, ⟨18, true, (260077/1000000)⟩, ⟨48, true, (259991/1000000)⟩, ⟨127, true, (191617/1000000)⟩, ⟨16, true, (16431/100000)⟩, ⟨169, true, (76917/500000)⟩, ⟨589, true, (139871/1000000)⟩, ⟨27, true, (140489/1000000)⟩, ⟨457, true, (115161/1000000)⟩, ⟨179, true, (115187/1000000)⟩, ⟨456, true, (75651/500000)⟩, ⟨35, true, (89379/125000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨146, false, (14667/20000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨389, false, (321788205913/500000000000)⟩, ⟨349, false, (410391232873/500000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨125, false, (82113768583/100000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨49, false, (41183216819/50000000000)⟩, ⟨38, false, (119079228901/250000000000)⟩, ⟨13, false, (656730421893/1000000000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨25, false, (129068607311/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨345, true, (124461/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 11, 12, 13, 15, 16, 19, 24, 27, 33, 50, 52, 53, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 28, [63, 3, 1], ⟨34, true, (420989/1000000)⟩⟩, ⟨.polynomial 30, [58, 55, 2], ⟨234, true, (81891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [39, 55, 62, 19, 1, 0, 53], ⟨347, true, (98231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [40, 56, 63, 20, 15, 11, 48], ⟨478, true, (154131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [39, 52, 18, 67, 4, 50, 23], ⟨679, true, (105389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 52, 63, 68, 14, 55, 12], ⟨146, true, (47173/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [39, 48, 6, 67, 71, 60, 11], ⟨267, true, (25159/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [39, 8, 61, 64, 73, 17, 16], ⟨16, true, (1027/6250)⟩⟩]
def state67 : List Endpoint := [⟨16, true, (1027/6250)⟩, ⟨267, true, (25159/250000)⟩, ⟨146, true, (47173/125000)⟩, ⟨679, true, (105389/1000000)⟩, ⟨478, true, (154131/1000000)⟩, ⟨347, true, (98231/500000)⟩, ⟨234, true, (81891/250000)⟩, ⟨34, true, (420989/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [39, 56, 12, 65, 16, 57, 15], ⟨468, true, (164219/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 50, 22, 62, 63, 29, 3], ⟨467, true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 52, 56, 7, 58, 4, 25], ⟨167, true, (139783/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [36, 49, 57, 13, 21, 22, 70], ⟨17, true, (77163/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [35, 1, 2, 55, 56, 52, 18], ⟨579, true, (30913/250000)⟩⟩, ⟨.polynomial 49, [6, 8], ⟨289, true, (5703/8000)⟩⟩, ⟨.polynomial 52, [77, 6, 62], ⟨13, true, (4379/12500)⟩⟩, ⟨.polynomial 54, [76, 3, 58], ⟨14, true, (170163/500000)⟩⟩]
def state68 : List Endpoint := [⟨14, true, (170163/500000)⟩, ⟨13, true, (4379/12500)⟩, ⟨289, true, (5703/8000)⟩, ⟨579, true, (30913/250000)⟩, ⟨17, true, (77163/500000)⟩, ⟨167, true, (139783/1000000)⟩, ⟨467, true, (138813/1000000)⟩, ⟨468, true, (164219/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨14, true, (170163/500000)⟩, ⟨13, true, (4379/12500)⟩, ⟨289, true, (5703/8000)⟩, ⟨579, true, (30913/250000)⟩, ⟨468, true, (164219/1000000)⟩, ⟨146, true, (47173/125000)⟩, ⟨679, true, (105389/1000000)⟩, ⟨478, true, (154131/1000000)⟩, ⟨589, true, (139871/1000000)⟩, ⟨457, true, (115161/1000000)⟩, ⟨35, true, (89379/125000)⟩, ⟨567, true, (105667/1000000)⟩, ⟨158, false, (821503254047/1000000000000)⟩, ⟨128, false, (41333306199/50000000000)⟩, ⟨258, false, (823791393513/1000000000000)⟩, ⟨249, false, (43801/50000)⟩, ⟨123, false, (329279793111/500000000000)⟩, ⟨234, false, (658019215301/1000000000000)⟩, ⟨34, false, (412930444847/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53079/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53079/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 7, 10, 11, 12, 32, 34, 37, 38, 40, 43, 44, 46, 47, 48, 52, 55, 56, 57, 59, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 80, 82, 83] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 56, [29, 27, 4], ⟨248, true, (350219/1000000)⟩⟩, ⟨.polynomial 60, [23, 8, 20], ⟨148, true, (340131/1000000)⟩⟩, ⟨.polynomial 62, [13, 5, 8], ⟨569, true, (83677/250000)⟩⟩, ⟨.polynomial 67, [2, 11, 5, 26, 17], ⟨489, true, (139941/1000000)⟩⟩, ⟨.polynomial 15, [34, 40, 9, 43, 33, 5, 22], ⟨126, true, (70859/500000)⟩⟩, ⟨.polynomial 69, [31, 32, 10, 36, 29, 4, 18], ⟨346, true, (141569/1000000)⟩⟩, ⟨.polynomial 70, [5, 9, 2, 34, 8, 15, 21], ⟨578, true, (39501/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [24, 1, 36, 39, 45, 8, 7], ⟨16, true, (164323/1000000)⟩⟩]
def state69 : List Endpoint := [⟨16, true, (164323/1000000)⟩, ⟨578, true, (39501/250000)⟩, ⟨346, true, (141569/1000000)⟩, ⟨126, true, (70859/500000)⟩, ⟨489, true, (139941/1000000)⟩, ⟨569, true, (83677/250000)⟩, ⟨148, true, (340131/1000000)⟩, ⟨248, true, (350219/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [24, 32, 3, 40, 7, 33, 6], ⟨468, true, (82111/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [21, 28, 2, 30, 19, 10, 44], ⟨37, true, (342079/1000000)⟩⟩, ⟨.polynomial 52, [46, 2, 34], ⟨13, true, (350323/1000000)⟩⟩, ⟨.polynomial 56, [40, 38, 2], ⟨248, true, (175111/500000)⟩⟩]
def state70 : List Endpoint := [⟨248, true, (175111/500000)⟩, ⟨13, true, (350323/1000000)⟩, ⟨37, true, (342079/1000000)⟩, ⟨468, true, (82111/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-89379/125000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-350323/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-175111/500000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-5703/8000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-83677/250000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-105389/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-342079/1000000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (89379/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((89379/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (350323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((350323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (175111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((175111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (5703/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((5703/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (83677/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((83677/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (105389/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((105389/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (342079/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((342079/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(218811/250000)), ((106241/200000),(218811/250000)), ((531141/1000000),(218811/250000)), ((106241/200000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((143647/500000),(343331/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(246643/500000)), ((814023/1000000),1)]

def box0 : Box := [((15821/125000),(59517/125000)), ((124051/1000000),(87019/200000)), ((284499/500000),(875539/1000000)), ((53079/100000),(875539/1000000)), ((530691/1000000),(875539/1000000)), ((53079/100000),(438129/500000)), ((5531/15625),(64577/100000)), ((61871/500000),(191673/500000)), ((57339/200000),(137451/200000)), ((417537/1000000),(195773/250000)), ((836633/1000000),1), ((16093/125000),(475719/1000000)), ((124051/1000000),(494379/1000000)), ((101689/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15821/125000)⟩, ⟨1,1,true,(124051/1000000)⟩, ⟨2,11,true,(16093/125000)⟩, ⟨3,2,true,(284499/500000)⟩, ⟨4,0,false,(59517/125000)⟩, ⟨5,12,true,(124051/1000000)⟩, ⟨6,11,false,(475719/1000000)⟩, ⟨7,1,false,(87019/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15821/125000),(59517/125000)), ((124051/1000000),(87019/200000)), ((284499/500000),(218867/250000)), ((53079/100000),(875539/1000000)), ((530691/1000000),(875539/1000000)), ((53079/100000),(438123/500000)), ((5531/15625),(322839/500000)), ((61883/500000),(191673/500000)), ((35877/125000),(137451/200000)), ((417537/1000000),(195773/250000)), ((418463/500000),1), ((16093/125000),(475719/1000000)), ((124051/1000000),(98711/200000)), ((813831/1000000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(418463/500000)⟩, ⟨7,13,true,(813831/1000000)⟩, ⟨8,2,false,(218867/250000)⟩, ⟨9,5,false,(438123/500000)⟩, ⟨10,7,true,(61883/500000)⟩, ⟨11,12,false,(98711/200000)⟩, ⟨12,6,false,(322839/500000)⟩, ⟨13,8,true,(35877/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15821/125000),(59517/125000)), ((124051/1000000),(87019/200000)), ((284499/500000),(218867/250000)), ((53079/100000),(218867/250000)), ((530691/1000000),(218867/250000)), ((53079/100000),(438117/500000)), ((70819/200000),(322839/500000)), ((61883/500000),(382989/1000000)), ((35877/125000),(686983/1000000)), ((104497/250000),(195761/250000)), ((418463/500000),1), ((16093/125000),(475719/1000000)), ((124051/1000000),(98711/200000)), ((813831/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,false,(195761/250000)⟩, ⟨15,7,false,(382989/1000000)⟩, ⟨16,6,true,(70819/200000)⟩, ⟨17,8,false,(686983/1000000)⟩, ⟨18,9,true,(104497/250000)⟩, ⟨19,4,false,(218867/250000)⟩, ⟨20,5,false,(438117/500000)⟩, ⟨21,3,false,(218867/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25497/200000),(59517/125000)), ((124207/1000000),(87019/200000)), ((142303/250000),(218867/250000)), ((53089/100000),(218867/250000)), ((53079/100000),(218867/250000)), ((53089/100000),(438117/500000)), ((70819/200000),(322839/500000)), ((61883/500000),(382989/1000000)), ((35877/125000),(686983/1000000)), ((104497/250000),(195761/250000)), ((418463/500000),1), ((64837/500000),(475719/1000000)), ((124051/1000000),(98711/200000)), ((813831/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(53079/100000)⟩, ⟨22,5,true,(265401/500000)⟩, ⟨23,3,true,(53089/100000)⟩, ⟨24,5,true,(53089/100000)⟩, ⟨0,0,true,(25497/200000)⟩, ⟨1,1,true,(124207/1000000)⟩, ⟨2,11,true,(64837/500000)⟩, ⟨3,2,true,(142303/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25497/200000),(476079/1000000)), ((124207/1000000),(434869/1000000)), ((142303/250000),(875301/1000000)), ((53089/100000),(218867/250000)), ((53079/100000),(218867/250000)), ((53089/100000),(876209/1000000)), ((70819/200000),(322839/500000)), ((61883/500000),(382989/1000000)), ((35877/125000),(686983/1000000)), ((104497/250000),(195761/250000)), ((418541/500000),1), ((64837/500000),(475577/1000000)), ((124207/1000000),(98711/200000)), ((101747/125000),1)]
def cutGroup4 : List Cut := [⟨4,0,false,(476079/1000000)⟩, ⟨5,12,true,(124207/1000000)⟩, ⟨6,11,false,(475577/1000000)⟩, ⟨7,1,false,(434869/1000000)⟩, ⟨7,10,true,(418541/500000)⟩, ⟨7,13,true,(101747/125000)⟩, ⟨8,2,false,(875301/1000000)⟩, ⟨9,5,false,(876209/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25497/200000),(476079/1000000)), ((124207/1000000),(434869/1000000)), ((142303/250000),(875301/1000000)), ((53089/100000),(218867/250000)), ((53079/100000),(218867/250000)), ((53089/100000),(876209/1000000)), ((3543/10000),(20171/31250)), ((123819/1000000),(191451/500000)), ((287213/1000000),(686857/1000000)), ((104497/250000),(782997/1000000)), ((418541/500000),1), ((64837/500000),(475577/1000000)), ((124207/1000000),(493461/1000000)), ((101747/125000),1)]
def cutGroup5 : List Cut := [⟨10,7,true,(123819/1000000)⟩, ⟨11,12,false,(493461/1000000)⟩, ⟨12,6,false,(20171/31250)⟩, ⟨13,8,true,(287213/1000000)⟩, ⟨14,9,false,(782997/1000000)⟩, ⟨15,7,false,(191451/500000)⟩, ⟨16,6,true,(3543/10000)⟩, ⟨17,8,false,(686857/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25497/200000),(476079/1000000)), ((124207/1000000),(434869/1000000)), ((142303/250000),(875301/1000000)), ((531141/1000000),(875301/1000000)), ((53089/100000),(875301/1000000)), ((531141/1000000),(876181/1000000)), ((3543/10000),(20171/31250)), ((123819/1000000),(191451/500000)), ((287213/1000000),(686857/1000000)), ((418259/1000000),(782997/1000000)), ((418541/500000),1), ((64837/500000),(475577/1000000)), ((124207/1000000),(493461/1000000)), ((101747/125000),1)]
def cutGroup6 : List Cut := [⟨18,9,true,(418259/1000000)⟩, ⟨19,4,false,(875301/1000000)⟩, ⟨20,5,false,(876181/1000000)⟩, ⟨21,3,false,(875301/1000000)⟩, ⟨21,4,true,(53089/100000)⟩, ⟨22,5,true,(33191/62500)⟩, ⟨23,3,true,(531141/1000000)⟩, ⟨24,5,true,(531141/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(875301/1000000)), ((531141/1000000),(875301/1000000)), ((53089/100000),(875301/1000000)), ((531141/1000000),(876181/1000000)), ((3543/10000),(20171/31250)), ((123819/1000000),(191451/500000)), ((287213/1000000),(686857/1000000)), ((418259/1000000),(782997/1000000)), ((418541/500000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(493461/1000000)), ((101747/125000),1)]
def cutGroup7 : List Cut := [⟨0,0,true,(127733/1000000)⟩, ⟨1,1,true,(124257/1000000)⟩, ⟨2,11,true,(129847/1000000)⟩, ⟨3,2,true,(284699/500000)⟩, ⟨4,0,false,(9519/20000)⟩, ⟨5,12,true,(124257/1000000)⟩, ⟨6,11,false,(475387/1000000)⟩, ⟨7,1,false,(434711/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(218811/250000)), ((531141/1000000),(875301/1000000)), ((53089/100000),(875301/1000000)), ((531141/1000000),(876181/1000000)), ((3543/10000),(645397/1000000)), ((123837/1000000),(191451/500000)), ((143647/500000),(686857/1000000)), ((418259/1000000),(782929/1000000)), ((209283/250000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(246643/500000)), ((814023/1000000),1)]
def cutGroup8 : List Cut := [⟨7,10,true,(209283/250000)⟩, ⟨7,13,true,(814023/1000000)⟩, ⟨8,2,false,(218811/250000)⟩, ⟨10,7,true,(123837/1000000)⟩, ⟨11,12,false,(246643/500000)⟩, ⟨12,6,false,(645397/1000000)⟩, ⟨13,8,true,(143647/500000)⟩, ⟨14,9,false,(782929/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127733/1000000),(9519/20000)), ((124257/1000000),(434711/1000000)), ((284699/500000),(218811/250000)), ((531141/1000000),(218811/250000)), ((531141/1000000),(218811/250000)), ((531141/1000000),(876163/1000000)), ((70881/200000),(645397/1000000)), ((123837/1000000),(382751/1000000)), ((143647/500000),(343331/500000)), ((10459/25000),(782929/1000000)), ((209283/250000),1), ((129847/1000000),(475387/1000000)), ((124257/1000000),(246643/500000)), ((814023/1000000),1)]
def cutGroup9 : List Cut := [⟨15,7,false,(382751/1000000)⟩, ⟨16,6,true,(70881/200000)⟩, ⟨17,8,false,(343331/500000)⟩, ⟨18,9,true,(10459/25000)⟩, ⟨19,4,false,(218811/250000)⟩, ⟨20,5,false,(876163/1000000)⟩, ⟨21,3,false,(218811/250000)⟩, ⟨21,4,true,(531141/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨23,3,true,(106241/200000)⟩, ⟨24,5,true,(106241/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  exact coordinate_bounds p hbox hs hstate70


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
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpmp
