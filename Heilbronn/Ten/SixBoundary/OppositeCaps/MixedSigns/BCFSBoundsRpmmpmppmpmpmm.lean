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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmppmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  exact ht16

def seeds : List Endpoint := [⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨139, false, (679204942791/1000000000000)⟩, ⟨359, false, (376187/500000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨237, false, (73664562153/125000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨235, false, (376187/500000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨45, false, (330410573499/500000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (302691686263/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (81963469/781250000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨349, true, (56778550757/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (167216251023/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35357079581/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21689621499/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21689621499/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2573012591/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2573012591/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (4310845777/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((4310845777/6250000000))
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
    cap_seed hs (3,4,1) true (35044761219/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((35044761219/40000000000))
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
    cap_seed hs (0,5,8) false (874838624343/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874838624343/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2575698357/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2575698357/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376399/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376399/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (330410573499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((330410573499/500000000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (81963469/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-81963469/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (24772689701/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-24772689701/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (133643495249/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-133643495249/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (56778550757/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-56778550757/200000000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (167216251023/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppmpmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-167216251023/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (-1,[369, 25]), (1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (-1,[179, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [27, 84, 77], ⟨357, false, (15747/31250)⟩⟩, ⟨.polynomial 1, [88, 74, 87, 76, 25], ⟨15, true, (13627/125000)⟩⟩, ⟨.polynomial 2, [94, 65, 92, 67, 11], ⟨24, true, (210237/1000000)⟩⟩, ⟨.polynomial 3, [90, 59, 86, 61, 31], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 4, [92, 56, 89, 61, 30], ⟨346, true, (15581/125000)⟩⟩, ⟨.polynomial 5, [91, 61, 88, 62, 33], ⟨138, true, (210381/1000000)⟩⟩, ⟨.polynomial 6, [89, 61, 88, 62, 34], ⟨389, true, (1988/15625)⟩⟩, ⟨.polynomial 7, [94, 59, 92, 61, 33], ⟨356, true, (1083/6250)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (1083/6250)⟩, ⟨389, true, (1988/15625)⟩, ⟨138, true, (210381/1000000)⟩, ⟨346, true, (15581/125000)⟩, ⟨358, true, (59993/500000)⟩, ⟨24, true, (210237/1000000)⟩, ⟨15, true, (13627/125000)⟩, ⟨357, false, (15747/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 70, 85, 79, 38], ⟨357, true, (68453/500000)⟩⟩, ⟨.polynomial 9, [96, 44, 7, 62, 15], ⟨59, true, (10841/100000)⟩⟩, ⟨.polynomial 10, [96, 45, 83, 64, 14], ⟨15, true, (55699/500000)⟩⟩, ⟨.polynomial 10, [97, 46, 84, 65, 32], ⟨139, true, (114747/1000000)⟩⟩, ⟨.polynomial 11, [96, 74, 89, 81, 11], ⟨27, true, (102983/1000000)⟩⟩, ⟨.polynomial 12, [79, 98, 60, 107, 77, 100, 41], ⟨256, true, (13701/125000)⟩⟩, ⟨.polynomial 13, [80, 97, 59, 108, 77, 101, 42], ⟨258, true, (151937/500000)⟩⟩, ⟨.polynomial 14, [80, 100, 58, 109, 79, 101, 43], ⟨126, true, (30613/250000)⟩⟩]
def state1 : List Endpoint := [⟨126, true, (30613/250000)⟩, ⟨258, true, (151937/500000)⟩, ⟨256, true, (13701/125000)⟩, ⟨27, true, (102983/1000000)⟩, ⟨139, true, (114747/1000000)⟩, ⟨15, true, (55699/500000)⟩, ⟨59, true, (10841/100000)⟩, ⟨357, true, (68453/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 99, 57, 110, 79, 102, 44], ⟨128, true, (304567/1000000)⟩⟩, ⟨.polynomial 16, [66, 7, 48, 104, 10, 94, 37], ⟨379, true, (3953/40000)⟩⟩, ⟨.polynomial 17, [104, 82, 70, 15, 103, 83, 37], ⟨16, true, (17983/125000)⟩⟩, ⟨.polynomial 18, [104, 80, 69, 112, 101, 5, 37], ⟨69, true, (109619/1000000)⟩⟩, ⟨.polynomial 19, [51, 86, 59, 82, 60, 5, 30], ⟨478, true, (46849/500000)⟩⟩, ⟨.polynomial 20, [79, 112, 102, 91, 108, 85, 49], ⟨256, true, (123453/1000000)⟩⟩, ⟨.polynomial 21, [110, 84, 80, 9, 103, 91, 49], ⟨247, true, (141/1000)⟩⟩, ⟨.polynomial 22, [20, 15, 87, 110, 114, 81, 41], ⟨46, true, (149543/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (149543/1000000)⟩, ⟨247, true, (141/1000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨478, true, (46849/500000)⟩, ⟨69, true, (109619/1000000)⟩, ⟨16, true, (17983/125000)⟩, ⟨379, true, (3953/40000)⟩, ⟨128, true, (304567/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [55, 78, 56, 15, 57, 20, 29], ⟨178, true, (12229/125000)⟩⟩, ⟨.polynomial 24, [89, 19, 84, 82, 88, 77, 42], ⟨468, true, (143803/1000000)⟩⟩, ⟨.polynomial 25, [119, 8, 88, 108, 103, 93, 31], ⟨27, true, (5281/50000)⟩⟩, ⟨.polynomial 26, [23, 8, 103, 79, 110, 65, 54], ⟨168, true, (28817/200000)⟩⟩, ⟨.polynomial 27, [115, 3, 24, 102, 111, 65, 48], ⟨137, true, (120023/1000000)⟩⟩, ⟨.polynomial 28, [87, 101, 110, 80, 116, 3, 57], ⟨568, true, (83057/500000)⟩⟩, ⟨.polynomial 29, [117, 63, 19, 12, 116, 64, 36], ⟨79, true, (115877/1000000)⟩⟩, ⟨.polynomial 30, [118, 62, 27, 0, 114, 65, 51], ⟨379, true, (119327/1000000)⟩⟩]
def state3 : List Endpoint := [⟨379, true, (119327/1000000)⟩, ⟨79, true, (115877/1000000)⟩, ⟨568, true, (83057/500000)⟩, ⟨137, true, (120023/1000000)⟩, ⟨168, true, (28817/200000)⟩, ⟨27, true, (5281/50000)⟩, ⟨468, true, (143803/1000000)⟩, ⟨178, true, (12229/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨379, true, (119327/1000000)⟩, ⟨79, true, (115877/1000000)⟩, ⟨568, true, (83057/500000)⟩, ⟨137, true, (120023/1000000)⟩, ⟨168, true, (28817/200000)⟩, ⟨27, true, (5281/50000)⟩, ⟨468, true, (143803/1000000)⟩, ⟨178, true, (12229/125000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨247, true, (141/1000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨478, true, (46849/500000)⟩, ⟨69, true, (109619/1000000)⟩, ⟨16, true, (17983/125000)⟩, ⟨128, true, (304567/1000000)⟩, ⟨126, true, (30613/250000)⟩, ⟨139, true, (114747/1000000)⟩, ⟨357, true, (68453/500000)⟩, ⟨356, true, (1083/6250)⟩, ⟨138, true, (210381/1000000)⟩, ⟨346, true, (15581/125000)⟩, ⟨358, true, (59993/500000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨248, false, (820989449/1250000000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨237, false, (73664562153/125000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨45, false, (330410573499/500000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (302691686263/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 23, 24, 26, 27, 28, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 74, 76, 77, 78, 80, 82, 83, 84, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 102, 104, 105, 109, 110, 111, 112, 113, 115, 116, 117, 119, 121, 122, 123, 124, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [75, 50, 14, 57, 73, 52, 25], ⟨279, true, (691/5000)⟩⟩, ⟨.polynomial 32, [6, 82, 73], ⟨25, true, (14581/50000)⟩⟩, ⟨.polynomial 33, [90, 10, 22], ⟨34, true, (367191/1000000)⟩⟩, ⟨.polynomial 34, [49, 84, 20], ⟨37, false, (322999/500000)⟩⟩, ⟨.polynomial 35, [92, 17, 69], ⟨13, true, (41233/125000)⟩⟩, ⟨.polynomial 36, [93, 17, 68], ⟨39, true, (295619/1000000)⟩⟩, ⟨.polynomial 37, [89, 7, 63], ⟨49, true, (301877/1000000)⟩⟩, ⟨.polynomial 38, [85, 81, 27], ⟨234, true, (38831/125000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (38831/125000)⟩, ⟨49, true, (301877/1000000)⟩, ⟨39, true, (295619/1000000)⟩, ⟨13, true, (41233/125000)⟩, ⟨37, false, (322999/500000)⟩, ⟨34, true, (367191/1000000)⟩, ⟨25, true, (14581/50000)⟩, ⟨279, true, (691/5000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [86, 18, 26], ⟨235, true, (389733/1000000)⟩⟩, ⟨.polynomial 40, [87, 24, 74], ⟨123, true, (77113/250000)⟩⟩, ⟨.polynomial 41, [84, 80, 16], ⟨248, true, (329803/1000000)⟩⟩, ⟨.polynomial 42, [20, 10, 68], ⟨249, true, (1861/5000)⟩⟩, ⟨.polynomial 43, [22, 82, 14], ⟨258, true, (382567/1000000)⟩⟩, ⟨.polynomial 44, [85, 12, 66], ⟨259, true, (1621/5000)⟩⟩, ⟨.polynomial 45, [29, 84, 18], ⟨128, true, (359537/1000000)⟩⟩, ⟨.polynomial 46, [32, 15, 68], ⟨359, true, (349233/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (349233/1000000)⟩, ⟨128, true, (359537/1000000)⟩, ⟨259, true, (1621/5000)⟩, ⟨258, true, (382567/1000000)⟩, ⟨249, true, (1861/5000)⟩, ⟨248, true, (329803/1000000)⟩, ⟨123, true, (77113/250000)⟩, ⟨235, true, (389733/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [74, 27, 23], ⟨148, true, (28453/100000)⟩⟩, ⟨.polynomial 48, [28, 74, 67], ⟨489, true, (139849/500000)⟩⟩, ⟨.polynomial 49, [4, 67], ⟨59, true, (7171/62500)⟩⟩, ⟨.polynomial 50, [108, 63], ⟨58, true, (370361/1000000)⟩⟩, ⟨.polynomial 51, [15, 16], ⟨17, true, (121563/1000000)⟩⟩, ⟨.polynomial 52, [11, 57], ⟨127, true, (65381/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 94, 103, 27, 111, 13], ⟨357, true, (152487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 95, 104, 28, 3, 10], ⟨578, true, (105941/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (105941/1000000)⟩, ⟨357, true, (152487/1000000)⟩, ⟨127, true, (65381/500000)⟩, ⟨17, true, (121563/1000000)⟩, ⟨58, true, (370361/1000000)⟩, ⟨59, true, (7171/62500)⟩, ⟨489, true, (139849/500000)⟩, ⟨148, true, (28453/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 94, 103, 116, 17, 12, 6], ⟨469, true, (151019/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 95, 104, 117, 26, 24, 75], ⟨679, true, (106261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 44, 108, 114, 106, 42, 80], ⟨169, true, (99927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 4, 108, 114, 107, 43, 81], ⟨179, true, (95309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [73, 93, 41, 116, 25, 96], ⟨346, true, (126569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [74, 94, 42, 117, 114, 98, 91], ⟨456, true, (72897/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 94, 109, 118, 114, 98, 13], ⟨146, true, (329047/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [73, 92, 112, 114, 123, 105, 41], ⟨267, true, (19457/200000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (19457/200000)⟩, ⟨146, true, (329047/1000000)⟩, ⟨456, true, (72897/500000)⟩, ⟨346, true, (126569/1000000)⟩, ⟨179, true, (95309/1000000)⟩, ⟨169, true, (99927/1000000)⟩, ⟨679, true, (106261/1000000)⟩, ⟨469, true, (151019/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [74, 93, 113, 115, 123, 21, 19], ⟨278, true, (12029/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 91, 12, 116, 119, 100, 52], ⟨378, true, (130479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 5, 108, 112, 32, 123, 119], ⟨56, true, (339989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [73, 6, 109, 113, 128, 30, 119], ⟨16, true, (6107/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [74, 7, 110, 114, 126, 30, 29], ⟨69, true, (15107/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 8, 111, 115, 109, 14, 98], ⟨567, true, (50697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [75, 103, 53, 116, 27, 105, 21], ⟨468, true, (38353/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [76, 104, 54, 117, 26, 60, 94], ⟨568, true, (182789/1000000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (182789/1000000)⟩, ⟨468, true, (38353/250000)⟩, ⟨567, true, (50697/500000)⟩, ⟨69, true, (15107/100000)⟩, ⟨16, true, (6107/40000)⟩, ⟨56, true, (339989/1000000)⟩, ⟨378, true, (130479/1000000)⟩, ⟨278, true, (12029/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 105, 55, 118, 7, 6, 47], ⟨678, true, (132511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 99, 19, 50, 27, 100, 95], ⟨579, true, (23507/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [76, 3, 112, 116, 117, 27], ⟨126, true, (3937/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [75, 99, 21, 115, 35, 112, 111], ⟨347, true, (190899/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [74, 2, 43, 116, 118, 14, 19], ⟨467, true, (16067/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [75, 3, 44, 117, 34, 105, 27], ⟨478, true, (15307/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [74, 104, 49, 2, 30, 105, 100], ⟨579, true, (120199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 104, 47, 3, 42, 131, 127], ⟨17, true, (18353/125000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (18353/125000)⟩, ⟨579, true, (120199/1000000)⟩, ⟨478, true, (15307/100000)⟩, ⟨467, true, (16067/125000)⟩, ⟨347, true, (190899/1000000)⟩, ⟨126, true, (3937/31250)⟩, ⟨579, true, (23507/200000)⟩, ⟨678, true, (132511/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (18353/125000)⟩, ⟨579, true, (120199/1000000)⟩, ⟨478, true, (15307/100000)⟩, ⟨467, true, (16067/125000)⟩, ⟨347, true, (190899/1000000)⟩, ⟨126, true, (3937/31250)⟩, ⟨678, true, (132511/1000000)⟩, ⟨568, true, (182789/1000000)⟩, ⟨468, true, (38353/250000)⟩, ⟨567, true, (50697/500000)⟩, ⟨69, true, (15107/100000)⟩, ⟨16, true, (6107/40000)⟩, ⟨56, true, (339989/1000000)⟩, ⟨267, true, (19457/200000)⟩, ⟨146, true, (329047/1000000)⟩, ⟨346, true, (126569/1000000)⟩, ⟨179, true, (95309/1000000)⟩, ⟨169, true, (99927/1000000)⟩, ⟨679, true, (106261/1000000)⟩, ⟨578, true, (105941/1000000)⟩, ⟨59, true, (7171/62500)⟩, ⟨128, true, (359537/1000000)⟩, ⟨235, true, (389733/1000000)⟩, ⟨39, true, (295619/1000000)⟩, ⟨25, true, (14581/50000)⟩, ⟨379, true, (119327/1000000)⟩, ⟨168, true, (28817/200000)⟩, ⟨178, true, (12229/125000)⟩, ⟨46, true, (149543/1000000)⟩, ⟨256, true, (123453/1000000)⟩, ⟨139, true, (114747/1000000)⟩, ⟨356, true, (1083/6250)⟩, ⟨138, true, (210381/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 29, 33, 39, 42, 46, 48, 52, 55, 56, 58, 64, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 131, 133, 134, 136, 137, 138, 139, 140, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [35, 58, 62, 2, 79, 21, 76], ⟨127, true, (187887/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [36, 59, 63, 3, 15, 27, 18], ⟨167, true, (68387/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [35, 60, 3, 21, 26, 94, 93], ⟨27, true, (6073/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 61, 4, 22, 93, 91, 26], ⟨37, true, (337143/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [37, 62, 5, 23, 75, 36, 34], ⟨137, true, (93781/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 63, 6, 24, 36, 74, 73], ⟨367, true, (25939/250000)⟩⟩, ⟨.polynomial 53, [96, 58], ⟨58, true, (87489/200000)⟩⟩, ⟨.polynomial 54, [1, 16], ⟨35, true, (89/125)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (89/125)⟩, ⟨58, true, (87489/200000)⟩, ⟨367, true, (25939/250000)⟩, ⟨137, true, (93781/500000)⟩, ⟨37, true, (337143/1000000)⟩, ⟨27, true, (6073/40000)⟩, ⟨167, true, (68387/500000)⟩, ⟨127, true, (187887/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [5, 93, 85], ⟨25, true, (13513/40000)⟩⟩, ⟨.polynomial 56, [98, 37, 24], ⟨34, true, (46139/125000)⟩⟩, ⟨.polynomial 57, [99, 21, 80], ⟨13, true, (13547/40000)⟩⟩, ⟨.polynomial 58, [100, 21, 79], ⟨39, true, (33707/100000)⟩⟩, ⟨.polynomial 59, [98, 12, 75], ⟨14, true, (41603/125000)⟩⟩, ⟨.polynomial 60, [95, 26, 7], ⟨237, true, (294041/1000000)⟩⟩, ⟨.polynomial 61, [92, 89, 22], ⟨248, true, (84853/250000)⟩⟩, ⟨.polynomial 62, [92, 14, 76], ⟨125, true, (373887/1000000)⟩⟩]
def state11 : List Endpoint := [⟨125, true, (373887/1000000)⟩, ⟨248, true, (84853/250000)⟩, ⟨237, true, (294041/1000000)⟩, ⟨14, true, (41603/125000)⟩, ⟨39, true, (33707/100000)⟩, ⟨13, true, (13547/40000)⟩, ⟨34, true, (46139/125000)⟩, ⟨25, true, (13513/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [45, 91, 23], ⟨258, true, (199621/500000)⟩⟩, ⟨.polynomial 64, [22, 92, 43], ⟨128, true, (363069/1000000)⟩⟩, ⟨.polynomial 65, [31, 93, 24], ⟨278, true, (80699/250000)⟩⟩, ⟨.polynomial 66, [82, 22, 17], ⟨146, true, (35831/100000)⟩⟩, ⟨.polynomial 67, [83, 22, 47], ⟨148, true, (171951/500000)⟩⟩, ⟨.polynomial 68, [23, 83, 79], ⟨489, true, (33907/100000)⟩⟩, ⟨.polynomial 69, [83, 31, 20], ⟨156, true, (10349/31250)⟩⟩, ⟨.polynomial 70, [32, 24, 41], ⟨569, true, (163927/500000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (163927/500000)⟩, ⟨156, true, (10349/31250)⟩, ⟨489, true, (33907/100000)⟩, ⟨148, true, (171951/500000)⟩, ⟨146, true, (35831/100000)⟩, ⟨278, true, (80699/250000)⟩, ⟨128, true, (363069/1000000)⟩, ⟨258, true, (199621/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 1, [16, 108, 13, 44, 75], ⟨15, true, (126587/1000000)⟩⟩, ⟨.polynomial 2, [119, 10, 117, 104, 65], ⟨24, true, (217031/1000000)⟩⟩, ⟨.polynomial 3, [18, 98, 114, 100, 81], ⟨358, true, (30503/250000)⟩⟩, ⟨.polynomial 7, [19, 97, 116, 98, 80], ⟨356, true, (175819/1000000)⟩⟩, ⟨.polynomial 71, [17, 1, 116, 99, 82], ⟨138, true, (217453/1000000)⟩⟩, ⟨.polynomial 8, [21, 106, 114, 51, 86], ⟨357, true, (155019/1000000)⟩⟩, ⟨.polynomial 10, [19, 90, 114, 101, 79], ⟨139, true, (30791/250000)⟩⟩, ⟨.polynomial 14, [110, 120, 11, 126, 109, 20, 86], ⟨126, true, (34523/250000)⟩⟩]
def state13 : List Endpoint := [⟨126, true, (34523/250000)⟩, ⟨139, true, (30791/250000)⟩, ⟨357, true, (155019/1000000)⟩, ⟨138, true, (217453/1000000)⟩, ⟨356, true, (175819/1000000)⟩, ⟨358, true, (30503/250000)⟩, ⟨24, true, (217031/1000000)⟩, ⟨15, true, (126587/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [112, 115, 97, 125, 17, 44, 74], ⟨46, true, (1701/10000)⟩⟩, ⟨.polynomial 17, [22, 111, 103, 7, 122, 112, 80], ⟨16, true, (38311/250000)⟩⟩, ⟨.polynomial 73, [92, 18, 93, 111, 50, 17, 75], ⟨178, true, (54143/500000)⟩⟩, ⟨.polynomial 20, [109, 128, 122, 117, 27, 113, 90], ⟨256, true, (125479/1000000)⟩⟩, ⟨.polynomial 21, [26, 113, 110, 33, 123, 22, 90], ⟨247, true, (154361/1000000)⟩⟩, ⟨.polynomial 74, [110, 112, 17, 118, 107, 22, 77], ⟨346, true, (863/6250)⟩⟩, ⟨.polynomial 75, [115, 17, 19, 105, 21, 101, 83], ⟨578, true, (124489/1000000)⟩⟩, ⟨.polynomial 26, [12, 5, 32, 109, 127, 16, 93], ⟨168, true, (173279/1000000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (173279/1000000)⟩, ⟨578, true, (124489/1000000)⟩, ⟨346, true, (863/6250)⟩, ⟨247, true, (154361/1000000)⟩, ⟨256, true, (125479/1000000)⟩, ⟨178, true, (54143/500000)⟩, ⟨16, true, (38311/250000)⟩, ⟨46, true, (1701/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨168, true, (173279/1000000)⟩, ⟨578, true, (124489/1000000)⟩, ⟨346, true, (863/6250)⟩, ⟨247, true, (154361/1000000)⟩, ⟨256, true, (125479/1000000)⟩, ⟨178, true, (54143/500000)⟩, ⟨16, true, (38311/250000)⟩, ⟨46, true, (1701/10000)⟩, ⟨126, true, (34523/250000)⟩, ⟨139, true, (30791/250000)⟩, ⟨357, true, (155019/1000000)⟩, ⟨138, true, (217453/1000000)⟩, ⟨356, true, (175819/1000000)⟩, ⟨358, true, (30503/250000)⟩, ⟨15, true, (126587/1000000)⟩, ⟨569, true, (163927/500000)⟩, ⟨489, true, (33907/100000)⟩, ⟨278, true, (80699/250000)⟩, ⟨128, true, (363069/1000000)⟩, ⟨248, true, (84853/250000)⟩, ⟨14, true, (41603/125000)⟩, ⟨39, true, (33707/100000)⟩, ⟨13, true, (13547/40000)⟩, ⟨25, true, (13513/40000)⟩, ⟨35, true, (89/125)⟩, ⟨58, true, (87489/200000)⟩, ⟨137, true, (93781/500000)⟩, ⟨37, true, (337143/1000000)⟩, ⟨27, true, (6073/40000)⟩, ⟨127, true, (187887/1000000)⟩, ⟨17, true, (18353/125000)⟩, ⟨579, true, (120199/1000000)⟩, ⟨478, true, (15307/100000)⟩, ⟨347, true, (190899/1000000)⟩, ⟨56, true, (339989/1000000)⟩, ⟨179, true, (95309/1000000)⟩, ⟨379, true, (119327/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨125, false, (825056649817/1000000000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 25, 27, 28, 29, 31, 32, 33, 35, 36, 37, 39, 40, 41, 42, 44, 52, 56, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [24, 35, 14, 36, 22, 31, 41], ⟨79, true, (28239/200000)⟩⟩, ⟨.polynomial 30, [25, 63, 14, 0, 93, 32, 53], ⟨379, true, (66857/500000)⟩⟩, ⟨.polynomial 31, [85, 64, 20, 68, 21, 37, 42], ⟨279, true, (154001/1000000)⟩⟩, ⟨.polynomial 33, [96, 10, 5], ⟨34, true, (20059/50000)⟩⟩, ⟨.polynomial 76, [62, 97, 16], ⟨56, false, (121417/200000)⟩⟩, ⟨.polynomial 35, [98, 11, 79], ⟨13, true, (84811/250000)⟩⟩, ⟨.polynomial 37, [96, 5, 72], ⟨49, true, (65439/200000)⟩⟩, ⟨.polynomial 38, [93, 89, 9], ⟨234, true, (4051/12500)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (4051/12500)⟩, ⟨49, true, (65439/200000)⟩, ⟨13, true, (84811/250000)⟩, ⟨56, false, (121417/200000)⟩, ⟨34, true, (20059/50000)⟩, ⟨279, true, (154001/1000000)⟩, ⟨379, true, (66857/500000)⟩, ⟨79, true, (28239/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [94, 12, 20], ⟨235, true, (197149/500000)⟩⟩, ⟨.polynomial 44, [90, 6, 40], ⟨259, true, (459/1250)⟩⟩, ⟨.polynomial 45, [18, 89, 10], ⟨128, true, (404371/1000000)⟩⟩, ⟨.polynomial 77, [44, 9, 77], ⟨349, true, (417613/1000000)⟩⟩, ⟨.polynomial 46, [22, 10, 43], ⟨359, true, (102233/250000)⟩⟩, ⟨.polynomial 47, [80, 45, 18], ⟨148, true, (88589/250000)⟩⟩, ⟨.polynomial 78, [79, 15, 19], ⟨158, true, (13031/40000)⟩⟩, ⟨.polynomial 79, [30, 10], ⟨59, true, (133293/1000000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (133293/1000000)⟩, ⟨158, true, (13031/40000)⟩, ⟨148, true, (88589/250000)⟩, ⟨359, true, (102233/250000)⟩, ⟨349, true, (417613/1000000)⟩, ⟨128, true, (404371/1000000)⟩, ⟨259, true, (459/1250)⟩, ⟨235, true, (197149/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 97, 105, 44, 40, 7], ⟨357, true, (77831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 29, 51, 110, 105, 26, 81], ⟨169, true, (26177/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 1, 107, 45, 106, 27, 82], ⟨179, true, (48101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [76, 93, 25, 112, 110, 97, 90], ⟨456, true, (72899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 94, 26, 113, 45, 33, 5], ⟨568, true, (4881/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [77, 94, 108, 114, 41, 98, 7], ⟨146, true, (187749/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [76, 89, 52, 112, 118, 104, 30], ⟨267, true, (9857/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [77, 90, 53, 113, 115, 99, 34], ⟨378, true, (131353/1000000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (131353/1000000)⟩, ⟨267, true, (9857/100000)⟩, ⟨146, true, (187749/500000)⟩, ⟨568, true, (4881/25000)⟩, ⟨456, true, (72899/500000)⟩, ⟨179, true, (48101/500000)⟩, ⟨169, true, (26177/250000)⟩, ⟨357, true, (77831/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [75, 26, 106, 110, 47, 48, 115], ⟨56, true, (35243/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [76, 27, 107, 111, 122, 19, 45], ⟨16, true, (80797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [77, 28, 108, 112, 120, 47, 19], ⟨69, true, (160493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [78, 29, 109, 113, 108, 10, 97], ⟨567, true, (50921/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [78, 102, 36, 114, 47, 104, 14], ⟨468, true, (20577/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 103, 37, 115, 46, 5, 34], ⟨678, true, (143371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [79, 97, 59, 33, 20, 98, 94], ⟨579, true, (122099/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [78, 96, 60, 112, 113, 11, 9], ⟨467, true, (68433/500000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (68433/500000)⟩, ⟨579, true, (122099/1000000)⟩, ⟨678, true, (143371/1000000)⟩, ⟨468, true, (20577/125000)⟩, ⟨567, true, (50921/500000)⟩, ⟨69, true, (160493/1000000)⟩, ⟨16, true, (80797/500000)⟩, ⟨56, true, (35243/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨467, true, (68433/500000)⟩, ⟨579, true, (122099/1000000)⟩, ⟨678, true, (143371/1000000)⟩, ⟨468, true, (20577/125000)⟩, ⟨567, true, (50921/500000)⟩, ⟨69, true, (160493/1000000)⟩, ⟨16, true, (80797/500000)⟩, ⟨56, true, (35243/100000)⟩, ⟨267, true, (9857/100000)⟩, ⟨146, true, (187749/500000)⟩, ⟨568, true, (4881/25000)⟩, ⟨179, true, (48101/500000)⟩, ⟨169, true, (26177/250000)⟩, ⟨357, true, (77831/500000)⟩, ⟨59, true, (133293/1000000)⟩, ⟨359, true, (102233/250000)⟩, ⟨349, true, (417613/1000000)⟩, ⟨128, true, (404371/1000000)⟩, ⟨235, true, (197149/500000)⟩, ⟨234, true, (4051/12500)⟩, ⟨13, true, (84811/250000)⟩, ⟨34, true, (20059/50000)⟩, ⟨279, true, (154001/1000000)⟩, ⟨379, true, (66857/500000)⟩, ⟨168, true, (173279/1000000)⟩, ⟨578, true, (124489/1000000)⟩, ⟨256, true, (125479/1000000)⟩, ⟨178, true, (54143/500000)⟩, ⟨139, true, (30791/250000)⟩, ⟨138, true, (217453/1000000)⟩, ⟨356, true, (175819/1000000)⟩, ⟨489, true, (33907/100000)⟩, ⟨248, true, (84853/250000)⟩, ⟨14, true, (41603/125000)⟩, ⟨39, true, (33707/100000)⟩, ⟨25, true, (13513/40000)⟩, ⟨35, true, (89/125)⟩, ⟨137, true, (93781/500000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 33, 36, 37, 41, 43, 44, 48, 51, 52, 53, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [46, 1, 22, 81, 19, 78, 16], ⟨347, true, (192831/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [47, 2, 23, 82, 33, 70, 32], ⟨478, true, (32681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 69, 39, 1, 17, 70, 66], ⟨579, true, (15817/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [46, 69, 26, 2, 23, 36, 91], ⟨17, true, (159903/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [44, 66, 70, 2, 87, 21, 84], ⟨127, true, (48483/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [45, 67, 71, 3, 14, 29, 17], ⟨167, true, (30093/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [44, 68, 3, 31, 41, 101, 100], ⟨27, true, (79857/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 69, 4, 32, 43, 99, 41], ⟨37, true, (173717/500000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (173717/500000)⟩, ⟨27, true, (79857/500000)⟩, ⟨167, true, (30093/200000)⟩, ⟨127, true, (48483/250000)⟩, ⟨17, true, (159903/1000000)⟩, ⟨579, true, (15817/125000)⟩, ⟨478, true, (32681/200000)⟩, ⟨347, true, (192831/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 70, 5, 33, 83, 37, 36], ⟨137, true, (195479/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 71, 6, 34, 39, 82, 81], ⟨367, true, (104097/1000000)⟩⟩, ⟨.polynomial 53, [46, 66], ⟨58, true, (448791/1000000)⟩⟩, ⟨.polynomial 54, [1, 15], ⟨35, true, (712789/1000000)⟩⟩, ⟨.polynomial 55, [5, 101, 93], ⟨25, true, (172857/500000)⟩⟩, ⟨.polynomial 57, [106, 19, 87], ⟨13, true, (173797/500000)⟩⟩, ⟨.polynomial 58, [107, 19, 86], ⟨39, true, (346493/1000000)⟩⟩, ⟨.polynomial 59, [105, 11, 82], ⟨14, true, (345903/1000000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (345903/1000000)⟩, ⟨39, true, (346493/1000000)⟩, ⟨13, true, (173797/500000)⟩, ⟨25, true, (172857/500000)⟩, ⟨35, true, (712789/1000000)⟩, ⟨58, true, (448791/1000000)⟩, ⟨367, true, (104097/1000000)⟩, ⟨137, true, (195479/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [102, 24, 6], ⟨237, true, (295667/1000000)⟩⟩, ⟨.polynomial 61, [99, 96, 20], ⟨248, true, (43827/125000)⟩⟩, ⟨.polynomial 62, [99, 13, 83], ⟨125, true, (94983/250000)⟩⟩, ⟨.polynomial 63, [45, 98, 29], ⟨258, true, (413719/1000000)⟩⟩, ⟨.polynomial 65, [28, 99, 22], ⟨278, true, (334941/1000000)⟩⟩, ⟨.polynomial 80, [34, 44, 18], ⟨359, true, (51989/125000)⟩⟩, ⟨.polynomial 66, [89, 22, 16], ⟨146, true, (380331/1000000)⟩⟩, ⟨.polynomial 67, [90, 21, 50], ⟨148, true, (364691/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (364691/1000000)⟩, ⟨146, true, (380331/1000000)⟩, ⟨359, true, (51989/125000)⟩, ⟨278, true, (334941/1000000)⟩, ⟨258, true, (413719/1000000)⟩, ⟨125, true, (94983/250000)⟩, ⟨248, true, (43827/125000)⟩, ⟨237, true, (295667/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [22, 90, 86], ⟨489, true, (69881/200000)⟩⟩, ⟨.polynomial 69, [90, 29, 19], ⟨156, true, (345307/1000000)⟩⟩, ⟨.polynomial 1, [14, 114, 12, 40, 81], ⟨15, true, (424/3125)⟩⟩, ⟨.polynomial 3, [15, 103, 119, 105, 86], ⟨358, true, (122101/1000000)⟩⟩, ⟨.polynomial 7, [16, 102, 121, 103, 85], ⟨356, true, (17593/100000)⟩⟩, ⟨.polynomial 71, [15, 1, 121, 104, 87], ⟨138, true, (218731/1000000)⟩⟩, ⟨.polynomial 8, [18, 111, 119, 48, 91], ⟨357, true, (155773/1000000)⟩⟩, ⟨.polynomial 9, [19, 95, 4, 9, 73], ⟨59, true, (140107/1000000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (140107/1000000)⟩, ⟨357, true, (155773/1000000)⟩, ⟨138, true, (218731/1000000)⟩, ⟨356, true, (17593/100000)⟩, ⟨358, true, (122101/1000000)⟩, ⟨15, true, (424/3125)⟩, ⟨156, true, (345307/1000000)⟩, ⟨489, true, (69881/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨59, true, (140107/1000000)⟩, ⟨357, true, (155773/1000000)⟩, ⟨138, true, (218731/1000000)⟩, ⟨356, true, (17593/100000)⟩, ⟨358, true, (122101/1000000)⟩, ⟨15, true, (424/3125)⟩, ⟨156, true, (345307/1000000)⟩, ⟨489, true, (69881/200000)⟩, ⟨148, true, (364691/1000000)⟩, ⟨146, true, (380331/1000000)⟩, ⟨278, true, (334941/1000000)⟩, ⟨258, true, (413719/1000000)⟩, ⟨125, true, (94983/250000)⟩, ⟨248, true, (43827/125000)⟩, ⟨237, true, (295667/1000000)⟩, ⟨14, true, (345903/1000000)⟩, ⟨39, true, (346493/1000000)⟩, ⟨13, true, (173797/500000)⟩, ⟨25, true, (172857/500000)⟩, ⟨35, true, (712789/1000000)⟩, ⟨58, true, (448791/1000000)⟩, ⟨137, true, (195479/1000000)⟩, ⟨37, true, (173717/500000)⟩, ⟨27, true, (79857/500000)⟩, ⟨17, true, (159903/1000000)⟩, ⟨579, true, (15817/125000)⟩, ⟨478, true, (32681/200000)⟩, ⟨347, true, (192831/1000000)⟩, ⟨16, true, (80797/500000)⟩, ⟨56, true, (35243/100000)⟩, ⟨179, true, (48101/500000)⟩, ⟨128, true, (404371/1000000)⟩, ⟨34, true, (20059/50000)⟩, ⟨379, true, (66857/500000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 38, 39, 43, 49, 53, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [17, 60, 84, 71, 49], ⟨139, true, (62211/500000)⟩⟩, ⟨.polynomial 14, [80, 90, 10, 95, 79, 18, 56], ⟨126, true, (141573/1000000)⟩⟩, ⟨.polynomial 72, [82, 85, 67, 94, 15, 31, 45], ⟨46, true, (45001/250000)⟩⟩, ⟨.polynomial 73, [61, 15, 62, 80, 33, 14, 45], ⟨178, true, (55679/500000)⟩⟩, ⟨.polynomial 20, [78, 96, 91, 86, 23, 82, 59], ⟨256, true, (125567/1000000)⟩⟩, ⟨.polynomial 21, [37, 82, 79, 28, 92, 19, 59], ⟨247, true, (159401/1000000)⟩⟩, ⟨.polynomial 74, [79, 81, 15, 87, 76, 19, 47], ⟨346, true, (17727/125000)⟩⟩, ⟨.polynomial 75, [84, 15, 17, 74, 18, 70, 52], ⟨578, true, (32487/250000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (32487/250000)⟩, ⟨346, true, (17727/125000)⟩, ⟨247, true, (159401/1000000)⟩, ⟨256, true, (125567/1000000)⟩, ⟨178, true, (55679/500000)⟩, ⟨46, true, (45001/250000)⟩, ⟨126, true, (141573/1000000)⟩, ⟨139, true, (62211/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 26, [12, 36, 28, 78, 96, 14, 62], ⟨168, true, (180167/1000000)⟩⟩, ⟨.polynomial 29, [28, 39, 14, 42, 26, 34, 47], ⟨79, true, (74607/500000)⟩⟩, ⟨.polynomial 30, [29, 68, 14, 0, 98, 35, 58], ⟨379, true, (136953/1000000)⟩⟩, ⟨.polynomial 31, [90, 69, 42, 73, 24, 41, 48], ⟨279, true, (160969/1000000)⟩⟩, ⟨.polynomial 33, [101, 9, 5], ⟨34, true, (20741/50000)⟩⟩, ⟨.polynomial 37, [99, 3, 75], ⟨49, true, (167607/500000)⟩⟩, ⟨.polynomial 38, [96, 92, 7], ⟨234, true, (40977/125000)⟩⟩, ⟨.polynomial 39, [97, 10, 18], ⟨235, true, (394497/1000000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (394497/1000000)⟩, ⟨234, true, (40977/125000)⟩, ⟨49, true, (167607/500000)⟩, ⟨34, true, (20741/50000)⟩, ⟨279, true, (160969/1000000)⟩, ⟨379, true, (136953/1000000)⟩, ⟨79, true, (74607/500000)⟩, ⟨168, true, (180167/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [14, 91, 7], ⟨128, true, (20737/50000)⟩⟩, ⟨.polynomial 77, [44, 6, 79], ⟨349, true, (6606/15625)⟩⟩, ⟨.polynomial 46, [19, 7, 43], ⟨359, true, (209631/500000)⟩⟩, ⟨.polynomial 47, [82, 45, 15], ⟨148, true, (367763/1000000)⟩⟩, ⟨.polynomial 78, [81, 12, 16], ⟨158, true, (167153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 98, 106, 44, 40, 5], ⟨357, true, (155801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [78, 97, 105, 114, 12, 10, 80], ⟨679, true, (117191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 26, 52, 112, 107, 22, 83], ⟨169, true, (105643/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (105643/1000000)⟩, ⟨679, true, (117191/1000000)⟩, ⟨357, true, (155801/1000000)⟩, ⟨158, true, (167153/500000)⟩, ⟨148, true, (367763/1000000)⟩, ⟨359, true, (209631/500000)⟩, ⟨349, true, (6606/15625)⟩, ⟨128, true, (20737/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 2, 109, 46, 108, 23, 84], ⟨179, true, (6021/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 95, 53, 114, 45, 29, 4], ⟨568, true, (198107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 95, 109, 115, 41, 99, 6], ⟨146, true, (386091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [77, 90, 51, 113, 119, 105, 25], ⟨267, true, (99/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [78, 91, 52, 114, 116, 100, 30], ⟨378, true, (13151/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 22, 107, 111, 47, 48, 116], ⟨56, true, (354573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 23, 108, 112, 123, 47, 45], ⟨16, true, (82309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [78, 24, 109, 113, 121, 47, 17], ⟨69, true, (81477/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (81477/500000)⟩, ⟨16, true, (82309/500000)⟩, ⟨56, true, (354573/1000000)⟩, ⟨378, true, (13151/100000)⟩, ⟨267, true, (99/1000)⟩, ⟨146, true, (386091/1000000)⟩, ⟨568, true, (198107/1000000)⟩, ⟨179, true, (6021/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [79, 25, 110, 114, 109, 10, 98], ⟨567, true, (50931/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [79, 103, 31, 115, 46, 105, 13], ⟨468, true, (168087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 104, 32, 116, 44, 5, 30], ⟨678, true, (147219/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [77, 60, 23, 112, 20, 109, 17], ⟨347, true, (97639/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [78, 61, 24, 113, 49, 101, 43], ⟨478, true, (8401/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [77, 100, 58, 1, 18, 101, 97], ⟨579, true, (7977/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [77, 100, 27, 2, 55, 53, 122], ⟨17, true, (81987/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [75, 97, 101, 2, 12, 30, 15], ⟨167, true, (30701/200000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (30701/200000)⟩, ⟨17, true, (81987/500000)⟩, ⟨579, true, (7977/62500)⟩, ⟨478, true, (8401/50000)⟩, ⟨347, true, (97639/500000)⟩, ⟨678, true, (147219/1000000)⟩, ⟨468, true, (168087/1000000)⟩, ⟨567, true, (50931/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨167, true, (30701/200000)⟩, ⟨17, true, (81987/500000)⟩, ⟨579, true, (7977/62500)⟩, ⟨478, true, (8401/50000)⟩, ⟨347, true, (97639/500000)⟩, ⟨678, true, (147219/1000000)⟩, ⟨468, true, (168087/1000000)⟩, ⟨567, true, (50931/500000)⟩, ⟨69, true, (81477/500000)⟩, ⟨16, true, (82309/500000)⟩, ⟨56, true, (354573/1000000)⟩, ⟨267, true, (99/1000)⟩, ⟨146, true, (386091/1000000)⟩, ⟨568, true, (198107/1000000)⟩, ⟨179, true, (6021/62500)⟩, ⟨679, true, (117191/1000000)⟩, ⟨357, true, (155801/1000000)⟩, ⟨128, true, (20737/50000)⟩, ⟨235, true, (394497/1000000)⟩, ⟨34, true, (20741/50000)⟩, ⟨279, true, (160969/1000000)⟩, ⟨379, true, (136953/1000000)⟩, ⟨578, true, (32487/250000)⟩, ⟨247, true, (159401/1000000)⟩, ⟨256, true, (125567/1000000)⟩, ⟨178, true, (55679/500000)⟩, ⟨139, true, (62211/500000)⟩, ⟨59, true, (140107/1000000)⟩, ⟨138, true, (218731/1000000)⟩, ⟨356, true, (17593/100000)⟩, ⟨39, true, (346493/1000000)⟩, ⟨25, true, (172857/500000)⟩, ⟨35, true, (712789/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 23, 24, 27, 28, 29, 32, 34, 35, 36, 39, 40, 42, 43, 56, 58, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 25, 22, 60, 29, 69, 68], ⟨367, true, (13027/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [34, 58, 3, 23, 32, 91, 90], ⟨27, true, (32213/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [35, 59, 4, 24, 34, 89, 32], ⟨37, true, (349761/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [36, 60, 5, 25, 73, 31, 29], ⟨137, true, (196721/1000000)⟩⟩, ⟨.polynomial 53, [36, 55], ⟨58, true, (56161/125000)⟩⟩, ⟨.polynomial 54, [4, 12], ⟨35, true, (22279/31250)⟩⟩, ⟨.polynomial 55, [4, 90, 82], ⟨25, true, (69413/200000)⟩⟩, ⟨.polynomial 57, [95, 16, 76], ⟨13, true, (175309/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (175309/500000)⟩, ⟨25, true, (69413/200000)⟩, ⟨35, true, (22279/31250)⟩, ⟨58, true, (56161/125000)⟩, ⟨137, true, (196721/1000000)⟩, ⟨37, true, (349761/1000000)⟩, ⟨27, true, (32213/200000)⟩, ⟨367, true, (13027/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [96, 16, 75], ⟨39, true, (174477/500000)⟩⟩, ⟨.polynomial 59, [94, 10, 71], ⟨14, true, (174987/500000)⟩⟩, ⟨.polynomial 60, [91, 21, 9], ⟨237, true, (37027/125000)⟩⟩, ⟨.polynomial 61, [88, 85, 17], ⟨248, true, (354087/1000000)⟩⟩, ⟨.polynomial 63, [36, 86, 25], ⟨258, true, (208337/500000)⟩⟩, ⟨.polynomial 81, [89, 33, 15], ⟨259, true, (381601/1000000)⟩⟩, ⟨.polynomial 65, [25, 88, 19], ⟨278, true, (339219/1000000)⟩⟩, ⟨.polynomial 80, [31, 36, 17], ⟨359, true, (210193/500000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (210193/500000)⟩, ⟨278, true, (339219/1000000)⟩, ⟨259, true, (381601/1000000)⟩, ⟨258, true, (208337/500000)⟩, ⟨248, true, (354087/1000000)⟩, ⟨237, true, (37027/125000)⟩, ⟨14, true, (174987/500000)⟩, ⟨39, true, (174477/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 67, [78, 19, 41], ⟨148, true, (186189/500000)⟩⟩, ⟨.polynomial 68, [20, 78, 74], ⟨489, true, (17701/50000)⟩⟩, ⟨.polynomial 69, [78, 25, 18], ⟨156, true, (348367/1000000)⟩⟩, ⟨.polynomial 70, [26, 21, 34], ⟨569, true, (69337/200000)⟩⟩, ⟨.polynomial 1, [14, 103, 12, 47, 70], ⟨15, true, (139059/1000000)⟩⟩, ⟨.polynomial 3, [15, 92, 108, 94, 75], ⟨358, true, (30529/250000)⟩⟩, ⟨.polynomial 7, [16, 91, 110, 92, 74], ⟨356, true, (175949/1000000)⟩⟩, ⟨.polynomial 71, [15, 1, 110, 93, 76], ⟨138, true, (109579/500000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (109579/500000)⟩, ⟨356, true, (175949/1000000)⟩, ⟨358, true, (30529/250000)⟩, ⟨15, true, (139059/1000000)⟩, ⟨569, true, (69337/200000)⟩, ⟨156, true, (348367/1000000)⟩, ⟨489, true, (17701/50000)⟩, ⟨148, true, (186189/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [18, 100, 108, 42, 80], ⟨357, true, (7791/50000)⟩⟩, ⟨.polynomial 9, [19, 84, 4, 9, 62], ⟨59, true, (35609/250000)⟩⟩, ⟨.polynomial 10, [18, 85, 109, 96, 74], ⟨139, true, (124849/1000000)⟩⟩, ⟨.polynomial 14, [105, 115, 39, 120, 104, 19, 81], ⟨126, true, (71281/500000)⟩⟩, ⟨.polynomial 82, [52, 19, 8, 121, 14, 116, 81], ⟨269, true, (127351/1000000)⟩⟩, ⟨.polynomial 72, [108, 111, 93, 120, 17, 39, 71], ⟨46, true, (182407/1000000)⟩⟩, ⟨.polynomial 83, [87, 108, 88, 53, 44, 18, 73], ⟨178, true, (11209/100000)⟩⟩, ⟨.polynomial 20, [104, 122, 117, 112, 25, 108, 85], ⟨256, true, (125583/1000000)⟩⟩]
def state31 : List Endpoint := [⟨256, true, (125583/1000000)⟩, ⟨178, true, (11209/100000)⟩, ⟨46, true, (182407/1000000)⟩, ⟨269, true, (127351/1000000)⟩, ⟨126, true, (71281/500000)⟩, ⟨139, true, (124849/1000000)⟩, ⟨59, true, (35609/250000)⟩, ⟨357, true, (7791/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [51, 108, 105, 30, 118, 21, 85], ⟨247, true, (2519/15625)⟩⟩, ⟨.polynomial 74, [105, 107, 45, 113, 102, 21, 73], ⟨346, true, (71427/500000)⟩⟩, ⟨.polynomial 75, [110, 17, 19, 100, 21, 96, 78], ⟨578, true, (65841/500000)⟩⟩, ⟨.polynomial 26, [13, 44, 30, 104, 122, 16, 88], ⟨168, true, (90809/500000)⟩⟩, ⟨.polynomial 84, [14, 44, 31, 103, 123, 16, 89], ⟨689, true, (180851/1000000)⟩⟩, ⟨.polynomial 29, [31, 51, 16, 58, 29, 39, 74], ⟨79, true, (37811/250000)⟩⟩, ⟨.polynomial 30, [32, 95, 16, 0, 125, 40, 85], ⟨379, true, (137603/1000000)⟩⟩, ⟨.polynomial 31, [117, 96, 56, 100, 27, 53, 75], ⟨279, true, (40691/250000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (40691/250000)⟩, ⟨379, true, (137603/1000000)⟩, ⟨79, true, (37811/250000)⟩, ⟨689, true, (180851/1000000)⟩, ⟨168, true, (90809/500000)⟩, ⟨578, true, (65841/500000)⟩, ⟨346, true, (71427/500000)⟩, ⟨247, true, (2519/15625)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨279, true, (40691/250000)⟩, ⟨379, true, (137603/1000000)⟩, ⟨79, true, (37811/250000)⟩, ⟨689, true, (180851/1000000)⟩, ⟨168, true, (90809/500000)⟩, ⟨578, true, (65841/500000)⟩, ⟨346, true, (71427/500000)⟩, ⟨247, true, (2519/15625)⟩, ⟨256, true, (125583/1000000)⟩, ⟨178, true, (11209/100000)⟩, ⟨46, true, (182407/1000000)⟩, ⟨269, true, (127351/1000000)⟩, ⟨126, true, (71281/500000)⟩, ⟨139, true, (124849/1000000)⟩, ⟨59, true, (35609/250000)⟩, ⟨357, true, (7791/50000)⟩, ⟨138, true, (109579/500000)⟩, ⟨356, true, (175949/1000000)⟩, ⟨358, true, (30529/250000)⟩, ⟨489, true, (17701/50000)⟩, ⟨278, true, (339219/1000000)⟩, ⟨248, true, (354087/1000000)⟩, ⟨14, true, (174987/500000)⟩, ⟨39, true, (174477/500000)⟩, ⟨13, true, (175309/500000)⟩, ⟨25, true, (69413/200000)⟩, ⟨35, true, (22279/31250)⟩, ⟨58, true, (56161/125000)⟩, ⟨137, true, (196721/1000000)⟩, ⟨37, true, (349761/1000000)⟩, ⟨27, true, (32213/200000)⟩, ⟨17, true, (81987/500000)⟩, ⟨579, true, (7977/62500)⟩, ⟨478, true, (8401/50000)⟩, ⟨347, true, (97639/500000)⟩, ⟨16, true, (82309/500000)⟩, ⟨56, true, (354573/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 49, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [91, 10, 6], ⟨34, true, (418261/1000000)⟩⟩, ⟨.polynomial 37, [89, 3, 65], ⟨49, true, (84311/250000)⟩⟩, ⟨.polynomial 38, [86, 82, 8], ⟨234, true, (164427/500000)⟩⟩, ⟨.polynomial 39, [87, 11, 20], ⟨235, true, (98633/250000)⟩⟩, ⟨.polynomial 45, [16, 81, 8], ⟨128, true, (20859/50000)⟩⟩, ⟨.polynomial 85, [82, 16, 8], ⟨289, true, (200601/500000)⟩⟩, ⟨.polynomial 77, [40, 7, 70], ⟨349, true, (425881/1000000)⟩⟩, ⟨.polynomial 46, [22, 8, 39], ⟨359, true, (84211/200000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (84211/200000)⟩, ⟨349, true, (425881/1000000)⟩, ⟨289, true, (200601/500000)⟩, ⟨128, true, (20859/50000)⟩, ⟨235, true, (98633/250000)⟩, ⟨234, true, (164427/500000)⟩, ⟨49, true, (84311/250000)⟩, ⟨34, true, (418261/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [73, 41, 17], ⟨148, true, (37311/100000)⟩⟩, ⟨.polynomial 78, [72, 14, 18], ⟨158, true, (84193/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 89, 97, 40, 36, 6], ⟨357, true, (6233/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [70, 88, 96, 105, 13, 11, 72], ⟨679, true, (7371/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 29, 48, 103, 98, 25, 74], ⟨169, true, (26473/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 2, 100, 42, 99, 26, 75], ⟨179, true, (96381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 86, 49, 105, 41, 32, 4], ⟨568, true, (24817/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 86, 100, 106, 37, 90, 6], ⟨146, true, (389617/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (389617/1000000)⟩, ⟨568, true, (24817/125000)⟩, ⟨179, true, (96381/1000000)⟩, ⟨169, true, (26473/250000)⟩, ⟨679, true, (7371/62500)⟩, ⟨357, true, (6233/40000)⟩, ⟨158, true, (84193/250000)⟩, ⟨148, true, (37311/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [69, 81, 47, 104, 110, 96, 28], ⟨267, true, (49561/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [70, 82, 48, 105, 107, 91, 33], ⟨378, true, (131563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 24, 98, 102, 43, 44, 107], ⟨56, true, (354991/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [69, 25, 99, 103, 114, 43, 41], ⟨16, true, (165619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [70, 26, 100, 104, 112, 43, 18], ⟨69, true, (40897/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 27, 101, 105, 100, 10, 89], ⟨567, true, (20373/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [71, 94, 34, 106, 43, 96, 13], ⟨468, true, (169331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 95, 35, 107, 43, 5, 32], ⟨678, true, (74167/500000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (74167/500000)⟩, ⟨468, true, (169331/1000000)⟩, ⟨567, true, (20373/200000)⟩, ⟨69, true, (40897/250000)⟩, ⟨16, true, (165619/1000000)⟩, ⟨56, true, (354991/1000000)⟩, ⟨378, true, (131563/1000000)⟩, ⟨267, true, (49561/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [69, 56, 24, 103, 21, 100, 17], ⟨347, true, (98067/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [70, 57, 25, 104, 46, 92, 44], ⟨478, true, (84777/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [69, 91, 54, 1, 18, 92, 88], ⟨579, true, (127823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 91, 28, 2, 51, 49, 113], ⟨17, true, (82599/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [67, 89, 92, 2, 12, 32, 15], ⟨167, true, (77179/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 38, 34, 92, 46, 101, 100], ⟨367, true, (26073/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [67, 91, 3, 35, 55, 123, 122], ⟨27, true, (161297/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 92, 4, 36, 57, 121, 54], ⟨37, true, (70083/200000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (70083/200000)⟩, ⟨27, true, (161297/1000000)⟩, ⟨367, true, (26073/250000)⟩, ⟨167, true, (77179/500000)⟩, ⟨17, true, (82599/500000)⟩, ⟨579, true, (127823/1000000)⟩, ⟨478, true, (84777/500000)⟩, ⟨347, true, (98067/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨37, true, (70083/200000)⟩, ⟨27, true, (161297/1000000)⟩, ⟨367, true, (26073/250000)⟩, ⟨167, true, (77179/500000)⟩, ⟨17, true, (82599/500000)⟩, ⟨579, true, (127823/1000000)⟩, ⟨478, true, (84777/500000)⟩, ⟨347, true, (98067/500000)⟩, ⟨678, true, (74167/500000)⟩, ⟨468, true, (169331/1000000)⟩, ⟨567, true, (20373/200000)⟩, ⟨69, true, (40897/250000)⟩, ⟨16, true, (165619/1000000)⟩, ⟨56, true, (354991/1000000)⟩, ⟨267, true, (49561/500000)⟩, ⟨146, true, (389617/1000000)⟩, ⟨568, true, (24817/125000)⟩, ⟨179, true, (96381/1000000)⟩, ⟨679, true, (7371/62500)⟩, ⟨357, true, (6233/40000)⟩, ⟨289, true, (200601/500000)⟩, ⟨128, true, (20859/50000)⟩, ⟨235, true, (98633/250000)⟩, ⟨34, true, (418261/1000000)⟩, ⟨279, true, (40691/250000)⟩, ⟨379, true, (137603/1000000)⟩, ⟨578, true, (65841/500000)⟩, ⟨247, true, (2519/15625)⟩, ⟨256, true, (125583/1000000)⟩, ⟨178, true, (11209/100000)⟩, ⟨139, true, (124849/1000000)⟩, ⟨59, true, (35609/250000)⟩, ⟨138, true, (109579/500000)⟩, ⟨35, true, (22279/31250)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨124, false, (17526757053/20000000000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24772689701/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 26, 27, 28, 31, 32, 33, 37, 39, 40, 41, 45, 46, 48, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [34, 58, 5, 26, 70, 32, 30], ⟨137, true, (197117/1000000)⟩⟩, ⟨.polynomial 53, [34, 53], ⟨58, true, (14043/31250)⟩⟩, ⟨.polynomial 54, [4, 12], ⟨35, true, (713007/1000000)⟩⟩, ⟨.polynomial 55, [4, 87, 79], ⟨25, true, (347297/1000000)⟩⟩, ⟨.polynomial 57, [92, 16, 73], ⟨13, true, (351619/1000000)⟩⟩, ⟨.polynomial 58, [93, 16, 72], ⟨39, true, (87397/250000)⟩⟩, ⟨.polynomial 59, [91, 10, 68], ⟨14, true, (175599/500000)⟩⟩, ⟨.polynomial 60, [88, 21, 9], ⟨237, true, (148207/500000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (148207/500000)⟩, ⟨14, true, (175599/500000)⟩, ⟨39, true, (87397/250000)⟩, ⟨13, true, (351619/1000000)⟩, ⟨25, true, (347297/1000000)⟩, ⟨35, true, (713007/1000000)⟩, ⟨58, true, (14043/31250)⟩, ⟨137, true, (197117/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 61, [85, 82, 17], ⟨248, true, (355331/1000000)⟩⟩, ⟨.polynomial 63, [37, 83, 25], ⟨258, true, (417119/1000000)⟩⟩, ⟨.polynomial 81, [86, 34, 15], ⟨259, true, (383587/1000000)⟩⟩, ⟨.polynomial 65, [25, 85, 19], ⟨278, true, (42557/125000)⟩⟩, ⟨.polynomial 80, [31, 37, 17], ⟨359, true, (421251/1000000)⟩⟩, ⟨.polynomial 67, [75, 19, 42], ⟨148, true, (93661/250000)⟩⟩, ⟨.polynomial 68, [20, 75, 72], ⟨489, true, (177777/500000)⟩⟩, ⟨.polynomial 69, [75, 25, 18], ⟨156, true, (349223/1000000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (349223/1000000)⟩, ⟨489, true, (177777/500000)⟩, ⟨148, true, (93661/250000)⟩, ⟨359, true, (421251/1000000)⟩, ⟨278, true, (42557/125000)⟩, ⟨259, true, (383587/1000000)⟩, ⟨258, true, (417119/1000000)⟩, ⟨248, true, (355331/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 70, [26, 21, 34], ⟨569, true, (43453/125000)⟩⟩, ⟨.polynomial 86, [43, 22, 75], ⟨589, true, (70501/200000)⟩⟩, ⟨.polynomial 1, [15, 101, 13, 49, 69], ⟨15, true, (2191/15625)⟩⟩, ⟨.polynomial 3, [16, 90, 106, 92, 74], ⟨358, true, (977/8000)⟩⟩, ⟨.polynomial 7, [17, 89, 108, 90, 73], ⟨356, true, (175961/1000000)⟩⟩, ⟨.polynomial 71, [16, 1, 108, 91, 75], ⟨138, true, (109651/500000)⟩⟩, ⟨.polynomial 8, [19, 98, 106, 44, 79], ⟨357, true, (38959/250000)⟩⟩, ⟨.polynomial 9, [20, 82, 4, 10, 61], ⟨59, true, (71571/500000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (71571/500000)⟩, ⟨357, true, (38959/250000)⟩, ⟨138, true, (109651/500000)⟩, ⟨356, true, (175961/1000000)⟩, ⟨358, true, (977/8000)⟩, ⟨15, true, (2191/15625)⟩, ⟨589, true, (70501/200000)⟩, ⟨569, true, (43453/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [19, 83, 107, 94, 73], ⟨139, true, (12499/100000)⟩⟩, ⟨.polynomial 87, [100, 7, 45, 84, 67], ⟨189, true, (23291/250000)⟩⟩, ⟨.polynomial 14, [104, 114, 41, 119, 103, 21, 81], ⟨126, true, (143071/1000000)⟩⟩, ⟨.polynomial 82, [55, 21, 10, 120, 16, 115, 81], ⟨269, true, (127759/1000000)⟩⟩, ⟨.polynomial 72, [107, 110, 92, 119, 19, 41, 71], ⟨46, true, (183121/1000000)⟩⟩, ⟨.polynomial 83, [87, 107, 3, 56, 46, 20, 73], ⟨178, true, (28117/250000)⟩⟩, ⟨.polynomial 20, [103, 121, 116, 111, 27, 107, 85], ⟨256, true, (15699/125000)⟩⟩, ⟨.polynomial 21, [54, 107, 104, 32, 117, 23, 85], ⟨247, true, (161677/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (161677/1000000)⟩, ⟨256, true, (15699/125000)⟩, ⟨178, true, (28117/250000)⟩, ⟨46, true, (183121/1000000)⟩, ⟨269, true, (127759/1000000)⟩, ⟨126, true, (143071/1000000)⟩, ⟨189, true, (23291/250000)⟩, ⟨139, true, (12499/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 74, [104, 106, 47, 112, 101, 23, 73], ⟨346, true, (143391/1000000)⟩⟩, ⟨.polynomial 75, [109, 19, 21, 99, 23, 95, 78], ⟨578, true, (26429/200000)⟩⟩, ⟨.polynomial 26, [14, 46, 32, 103, 121, 18, 88], ⟨168, true, (91021/500000)⟩⟩, ⟨.polynomial 84, [15, 46, 33, 102, 122, 18, 89], ⟨689, true, (181249/1000000)⟩⟩, ⟨.polynomial 29, [33, 53, 17, 61, 31, 41, 74], ⟨79, true, (75899/500000)⟩⟩, ⟨.polynomial 30, [34, 95, 17, 0, 124, 42, 85], ⟨379, true, (137751/1000000)⟩⟩, ⟨.polynomial 31, [116, 96, 59, 99, 29, 55, 75], ⟨279, true, (10203/62500)⟩⟩, ⟨.polynomial 33, [127, 10, 6], ⟨34, true, (52439/125000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (52439/125000)⟩, ⟨279, true, (10203/62500)⟩, ⟨379, true, (137751/1000000)⟩, ⟨79, true, (75899/500000)⟩, ⟨689, true, (181249/1000000)⟩, ⟨168, true, (91021/500000)⟩, ⟨578, true, (26429/200000)⟩, ⟨346, true, (143391/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨34, true, (52439/125000)⟩, ⟨279, true, (10203/62500)⟩, ⟨379, true, (137751/1000000)⟩, ⟨79, true, (75899/500000)⟩, ⟨689, true, (181249/1000000)⟩, ⟨168, true, (91021/500000)⟩, ⟨578, true, (26429/200000)⟩, ⟨346, true, (143391/1000000)⟩, ⟨247, true, (161677/1000000)⟩, ⟨256, true, (15699/125000)⟩, ⟨178, true, (28117/250000)⟩, ⟨269, true, (127759/1000000)⟩, ⟨126, true, (143071/1000000)⟩, ⟨139, true, (12499/100000)⟩, ⟨59, true, (71571/500000)⟩, ⟨357, true, (38959/250000)⟩, ⟨138, true, (109651/500000)⟩, ⟨356, true, (175961/1000000)⟩, ⟨489, true, (177777/500000)⟩, ⟨248, true, (355331/1000000)⟩, ⟨14, true, (175599/500000)⟩, ⟨39, true, (87397/250000)⟩, ⟨13, true, (351619/1000000)⟩, ⟨25, true, (347297/1000000)⟩, ⟨35, true, (713007/1000000)⟩, ⟨137, true, (197117/1000000)⟩, ⟨37, true, (70083/200000)⟩, ⟨27, true, (161297/1000000)⟩, ⟨17, true, (82599/500000)⟩, ⟨579, true, (127823/1000000)⟩, ⟨478, true, (84777/500000)⟩, ⟨347, true, (98067/500000)⟩, ⟨56, true, (354991/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 25, 31, 33, 34, 35, 36, 37, 39, 40, 41, 44, 45, 46, 47, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 37, [82, 3, 59], ⟨49, true, (168899/500000)⟩⟩, ⟨.polynomial 38, [79, 75, 8], ⟨234, true, (329391/1000000)⟩⟩, ⟨.polynomial 39, [80, 11, 19], ⟨235, true, (394553/1000000)⟩⟩, ⟨.polynomial 45, [15, 74, 8], ⟨128, true, (418113/1000000)⟩⟩, ⟨.polynomial 85, [75, 15, 8], ⟨289, true, (50251/125000)⟩⟩, ⟨.polynomial 77, [36, 7, 64], ⟨349, true, (85377/200000)⟩⟩, ⟨.polynomial 46, [21, 8, 35], ⟨359, true, (42141/100000)⟩⟩, ⟨.polynomial 47, [67, 37, 17], ⟨148, true, (187511/500000)⟩⟩]
def state42 : List Endpoint := [⟨148, true, (187511/500000)⟩, ⟨359, true, (42141/100000)⟩, ⟨349, true, (85377/200000)⟩, ⟨289, true, (50251/125000)⟩, ⟨128, true, (418113/1000000)⟩, ⟨235, true, (394553/1000000)⟩, ⟨234, true, (329391/1000000)⟩, ⟨49, true, (168899/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 81, 89, 35, 32, 5], ⟨357, true, (155839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 80, 88, 97, 12, 10, 65], ⟨679, true, (59069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 27, 42, 95, 90, 23, 67], ⟨169, true, (21193/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 2, 92, 37, 91, 24, 68], ⟨179, true, (24099/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 77, 91, 97, 32, 81, 4], ⟨146, true, (390737/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 73, 41, 95, 101, 87, 25], ⟨267, true, (19837/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 21, 88, 92, 37, 38, 97], ⟨56, true, (88777/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 22, 89, 93, 104, 37, 35], ⟨16, true, (165933/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (165933/1000000)⟩, ⟨56, true, (88777/250000)⟩, ⟨267, true, (19837/200000)⟩, ⟨146, true, (390737/1000000)⟩, ⟨179, true, (24099/250000)⟩, ⟨169, true, (21193/200000)⟩, ⟨679, true, (59069/500000)⟩, ⟨357, true, (155839/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [61, 23, 90, 94, 102, 37, 15], ⟨69, true, (40939/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 24, 91, 95, 90, 8, 80], ⟨567, true, (101867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 84, 30, 96, 37, 86, 10], ⟨468, true, (10611/62500)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [60, 48, 20, 92, 17, 89, 13], ⟨347, true, (196401/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 49, 21, 93, 39, 82, 38], ⟨478, true, (85011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 81, 46, 1, 14, 82, 78], ⟨579, true, (6393/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 81, 24, 2, 44, 42, 102], ⟨17, true, (165563/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 79, 82, 2, 10, 28, 12], ⟨167, true, (154619/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (154619/1000000)⟩, ⟨17, true, (165563/1000000)⟩, ⟨579, true, (6393/50000)⟩, ⟨478, true, (85011/500000)⟩, ⟨347, true, (196401/1000000)⟩, ⟨468, true, (10611/62500)⟩, ⟨567, true, (101867/1000000)⟩, ⟨69, true, (40939/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 34, 30, 82, 41, 90, 89], ⟨367, true, (26083/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [58, 81, 3, 31, 48, 112, 111], ⟨27, true, (80669/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 82, 4, 32, 50, 110, 47], ⟨37, true, (350593/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 83, 5, 33, 94, 43, 40], ⟨137, true, (39449/200000)⟩⟩, ⟨.polynomial 53, [52, 78], ⟨58, true, (224713/500000)⟩⟩, ⟨.polynomial 54, [4, 11], ⟨35, true, (713049/1000000)⟩⟩, ⟨.polynomial 55, [4, 111, 103], ⟨25, true, (173669/500000)⟩⟩, ⟨.polynomial 57, [116, 15, 97], ⟨13, true, (351933/1000000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (351933/1000000)⟩, ⟨25, true, (173669/500000)⟩, ⟨35, true, (713049/1000000)⟩, ⟨58, true, (224713/500000)⟩, ⟨137, true, (39449/200000)⟩, ⟨37, true, (350593/1000000)⟩, ⟨27, true, (80669/500000)⟩, ⟨367, true, (26083/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨13, true, (351933/1000000)⟩, ⟨25, true, (173669/500000)⟩, ⟨35, true, (713049/1000000)⟩, ⟨58, true, (224713/500000)⟩, ⟨137, true, (39449/200000)⟩, ⟨37, true, (350593/1000000)⟩, ⟨27, true, (80669/500000)⟩, ⟨367, true, (26083/250000)⟩, ⟨167, true, (154619/1000000)⟩, ⟨17, true, (165563/1000000)⟩, ⟨579, true, (6393/50000)⟩, ⟨478, true, (85011/500000)⟩, ⟨347, true, (196401/1000000)⟩, ⟨468, true, (10611/62500)⟩, ⟨567, true, (101867/1000000)⟩, ⟨69, true, (40939/250000)⟩, ⟨16, true, (165933/1000000)⟩, ⟨56, true, (88777/250000)⟩, ⟨267, true, (19837/200000)⟩, ⟨146, true, (390737/1000000)⟩, ⟨179, true, (24099/250000)⟩, ⟨679, true, (59069/500000)⟩, ⟨357, true, (155839/1000000)⟩, ⟨289, true, (50251/125000)⟩, ⟨128, true, (418113/1000000)⟩, ⟨235, true, (394553/1000000)⟩, ⟨34, true, (52439/125000)⟩, ⟨279, true, (10203/62500)⟩, ⟨379, true, (137751/1000000)⟩, ⟨578, true, (26429/200000)⟩, ⟨247, true, (161677/1000000)⟩, ⟨256, true, (15699/125000)⟩, ⟨59, true, (71571/500000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 29, 32, 33, 34, 38, 40, 41, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [85, 15, 64], ⟨39, true, (87439/250000)⟩⟩, ⟨.polynomial 59, [83, 10, 61], ⟨14, true, (351563/1000000)⟩⟩, ⟨.polynomial 60, [80, 20, 9], ⟨237, true, (296517/1000000)⟩⟩, ⟨.polynomial 61, [77, 74, 16], ⟨248, true, (5559/15625)⟩⟩, ⟨.polynomial 81, [77, 31, 14], ⟨259, true, (96027/250000)⟩⟩, ⟨.polynomial 80, [27, 33, 15], ⟨359, true, (8429/20000)⟩⟩, ⟨.polynomial 68, [17, 65, 62], ⟨489, true, (178011/500000)⟩⟩, ⟨.polynomial 69, [65, 21, 15], ⟨156, true, (174743/500000)⟩⟩]
def state46 : List Endpoint := [⟨156, true, (174743/500000)⟩, ⟨489, true, (178011/500000)⟩, ⟨359, true, (8429/20000)⟩, ⟨259, true, (96027/250000)⟩, ⟨248, true, (5559/15625)⟩, ⟨237, true, (296517/1000000)⟩, ⟨14, true, (351563/1000000)⟩, ⟨39, true, (87439/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [22, 18, 29], ⟨569, true, (69573/200000)⟩⟩, ⟨.polynomial 86, [38, 19, 65], ⟨589, true, (70601/200000)⟩⟩, ⟨.polynomial 1, [12, 90, 10, 42, 59], ⟨15, true, (140581/1000000)⟩⟩, ⟨.polynomial 3, [13, 79, 95, 81, 64], ⟨358, true, (12213/100000)⟩⟩, ⟨.polynomial 7, [14, 78, 97, 79, 63], ⟨356, true, (175967/1000000)⟩⟩, ⟨.polynomial 71, [13, 1, 97, 80, 65], ⟨138, true, (219347/1000000)⟩⟩, ⟨.polynomial 8, [16, 87, 95, 39, 69], ⟨357, true, (31169/200000)⟩⟩, ⟨.polynomial 9, [17, 72, 4, 9, 52], ⟨59, true, (2867/20000)⟩⟩]
def state47 : List Endpoint := [⟨59, true, (2867/20000)⟩, ⟨357, true, (31169/200000)⟩, ⟨138, true, (219347/1000000)⟩, ⟨356, true, (175967/1000000)⟩, ⟨358, true, (12213/100000)⟩, ⟨15, true, (140581/1000000)⟩, ⟨589, true, (70601/200000)⟩, ⟨569, true, (69573/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 10, [16, 73, 96, 83, 63], ⟨139, true, (62517/500000)⟩⟩, ⟨.polynomial 87, [89, 7, 40, 74, 58], ⟨189, true, (46663/500000)⟩⟩, ⟨.polynomial 14, [93, 103, 37, 108, 92, 18, 71], ⟨126, true, (143233/1000000)⟩⟩, ⟨.polynomial 82, [50, 18, 10, 109, 14, 104, 71], ⟨269, true, (127867/1000000)⟩⟩, ⟨.polynomial 72, [96, 99, 82, 108, 16, 37, 62], ⟨46, true, (183363/1000000)⟩⟩, ⟨.polynomial 83, [77, 96, 3, 51, 41, 17, 64], ⟨178, true, (56301/500000)⟩⟩, ⟨.polynomial 20, [92, 110, 105, 100, 24, 96, 75], ⟨256, true, (125597/1000000)⟩⟩, ⟨.polynomial 21, [49, 96, 93, 29, 106, 20, 75], ⟨247, true, (161849/1000000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (161849/1000000)⟩, ⟨256, true, (125597/1000000)⟩, ⟨178, true, (56301/500000)⟩, ⟨46, true, (183363/1000000)⟩, ⟨269, true, (127867/1000000)⟩, ⟨126, true, (143233/1000000)⟩, ⟨189, true, (46663/500000)⟩, ⟨139, true, (62517/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [93, 95, 43, 101, 90, 20, 64], ⟨346, true, (143567/1000000)⟩⟩, ⟨.polynomial 88, [21, 35, 18, 98, 48, 88, 68], ⟨578, true, (132333/1000000)⟩⟩, ⟨.polynomial 26, [14, 42, 29, 92, 110, 18, 78], ⟨168, true, (7287/40000)⟩⟩, ⟨.polynomial 84, [15, 42, 30, 91, 111, 18, 79], ⟨689, true, (45339/250000)⟩⟩, ⟨.polynomial 29, [30, 48, 17, 56, 28, 38, 65], ⟨79, true, (30391/200000)⟩⟩, ⟨.polynomial 30, [31, 85, 17, 0, 113, 39, 75], ⟨379, true, (13779/100000)⟩⟩, ⟨.polynomial 31, [105, 86, 54, 89, 26, 50, 66], ⟨279, true, (40857/250000)⟩⟩, ⟨.polynomial 33, [116, 10, 6], ⟨34, true, (41993/100000)⟩⟩]
def state49 : List Endpoint := [⟨34, true, (41993/100000)⟩, ⟨279, true, (40857/250000)⟩, ⟨379, true, (13779/100000)⟩, ⟨79, true, (30391/200000)⟩, ⟨689, true, (45339/250000)⟩, ⟨168, true, (7287/40000)⟩, ⟨578, true, (132333/1000000)⟩, ⟨346, true, (143567/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨34, true, (41993/100000)⟩, ⟨279, true, (40857/250000)⟩, ⟨379, true, (13779/100000)⟩, ⟨79, true, (30391/200000)⟩, ⟨689, true, (45339/250000)⟩, ⟨168, true, (7287/40000)⟩, ⟨578, true, (132333/1000000)⟩, ⟨346, true, (143567/1000000)⟩, ⟨247, true, (161849/1000000)⟩, ⟨256, true, (125597/1000000)⟩, ⟨178, true, (56301/500000)⟩, ⟨269, true, (127867/1000000)⟩, ⟨126, true, (143233/1000000)⟩, ⟨139, true, (62517/500000)⟩, ⟨59, true, (2867/20000)⟩, ⟨357, true, (31169/200000)⟩, ⟨138, true, (219347/1000000)⟩, ⟨356, true, (175967/1000000)⟩, ⟨489, true, (178011/500000)⟩, ⟨248, true, (5559/15625)⟩, ⟨14, true, (351563/1000000)⟩, ⟨39, true, (87439/250000)⟩, ⟨13, true, (351933/1000000)⟩, ⟨25, true, (173669/500000)⟩, ⟨35, true, (713049/1000000)⟩, ⟨137, true, (39449/200000)⟩, ⟨37, true, (350593/1000000)⟩, ⟨27, true, (80669/500000)⟩, ⟨17, true, (165563/1000000)⟩, ⟨579, true, (6393/50000)⟩, ⟨478, true, (85011/500000)⟩, ⟨347, true, (196401/1000000)⟩, ⟨56, true, (88777/250000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 25, 28, 30, 31, 32, 33, 34, 36, 37, 38, 41, 42, 43, 44, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [82, 3, 59], ⟨49, true, (67591/200000)⟩⟩, ⟨.polynomial 38, [79, 75, 8], ⟨234, true, (329567/1000000)⟩⟩, ⟨.polynomial 39, [80, 11, 19], ⟨235, true, (98641/250000)⟩⟩, ⟨.polynomial 45, [15, 74, 8], ⟨128, true, (52301/125000)⟩⟩, ⟨.polynomial 85, [75, 15, 8], ⟨289, true, (402223/1000000)⟩⟩, ⟨.polynomial 77, [36, 7, 64], ⟨349, true, (427191/1000000)⟩⟩, ⟨.polynomial 46, [21, 8, 35], ⟨359, true, (84299/200000)⟩⟩, ⟨.polynomial 47, [67, 37, 17], ⟨148, true, (46953/125000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (46953/125000)⟩, ⟨359, true, (84299/200000)⟩, ⟨349, true, (427191/1000000)⟩, ⟨289, true, (402223/1000000)⟩, ⟨128, true, (52301/125000)⟩, ⟨235, true, (98641/250000)⟩, ⟨234, true, (329567/1000000)⟩, ⟨49, true, (67591/200000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 81, 89, 35, 32, 5], ⟨357, true, (155847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [63, 80, 88, 97, 12, 10, 65], ⟨679, true, (29551/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 27, 42, 95, 90, 23, 67], ⟨169, true, (105987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 2, 92, 37, 91, 24, 68], ⟨179, true, (96401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [62, 77, 91, 97, 32, 81, 4], ⟨146, true, (391077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [61, 73, 41, 95, 101, 87, 25], ⟨267, true, (19841/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 21, 88, 92, 37, 38, 97], ⟨56, true, (355141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 22, 89, 93, 104, 37, 35], ⟨16, true, (166029/1000000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (166029/1000000)⟩, ⟨56, true, (355141/1000000)⟩, ⟨267, true, (19841/200000)⟩, ⟨146, true, (391077/1000000)⟩, ⟨179, true, (96401/1000000)⟩, ⟨169, true, (105987/1000000)⟩, ⟨679, true, (29551/250000)⟩, ⟨357, true, (155847/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [61, 23, 90, 94, 102, 37, 15], ⟨69, true, (81901/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 24, 91, 95, 90, 8, 80], ⟨567, true, (101869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 84, 30, 96, 37, 86, 10], ⟨468, true, (42481/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [60, 48, 20, 92, 17, 89, 13], ⟨347, true, (196479/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [61, 49, 21, 93, 39, 82, 38], ⟨478, true, (21271/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 81, 46, 1, 14, 82, 78], ⟨579, true, (127869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 81, 24, 2, 44, 42, 102], ⟨17, true, (20709/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 79, 82, 2, 10, 28, 12], ⟨167, true, (154699/1000000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (154699/1000000)⟩, ⟨17, true, (20709/125000)⟩, ⟨579, true, (127869/1000000)⟩, ⟨478, true, (21271/125000)⟩, ⟨347, true, (196479/1000000)⟩, ⟨468, true, (42481/250000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨69, true, (81901/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 34, 30, 82, 41, 90, 89], ⟨367, true, (52173/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [58, 81, 3, 31, 48, 112, 111], ⟨27, true, (80673/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 82, 4, 32, 50, 110, 47], ⟨37, true, (350649/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 83, 5, 33, 94, 43, 40], ⟨137, true, (49321/250000)⟩⟩, ⟨.polynomial 53, [52, 78], ⟨58, true, (112363/250000)⟩⟩, ⟨.polynomial 54, [4, 11], ⟨35, true, (142613/200000)⟩⟩, ⟨.polynomial 55, [4, 111, 103], ⟨25, true, (173673/500000)⟩⟩, ⟨.polynomial 57, [116, 15, 97], ⟨13, true, (352029/1000000)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (352029/1000000)⟩, ⟨25, true, (173673/500000)⟩, ⟨35, true, (142613/200000)⟩, ⟨58, true, (112363/250000)⟩, ⟨137, true, (49321/250000)⟩, ⟨37, true, (350649/1000000)⟩, ⟨27, true, (80673/500000)⟩, ⟨367, true, (52173/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨13, true, (352029/1000000)⟩, ⟨25, true, (173673/500000)⟩, ⟨35, true, (142613/200000)⟩, ⟨58, true, (112363/250000)⟩, ⟨137, true, (49321/250000)⟩, ⟨37, true, (350649/1000000)⟩, ⟨27, true, (80673/500000)⟩, ⟨367, true, (52173/500000)⟩, ⟨167, true, (154699/1000000)⟩, ⟨17, true, (20709/125000)⟩, ⟨579, true, (127869/1000000)⟩, ⟨478, true, (21271/125000)⟩, ⟨347, true, (196479/1000000)⟩, ⟨468, true, (42481/250000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨69, true, (81901/500000)⟩, ⟨16, true, (166029/1000000)⟩, ⟨56, true, (355141/1000000)⟩, ⟨267, true, (19841/200000)⟩, ⟨146, true, (391077/1000000)⟩, ⟨179, true, (96401/1000000)⟩, ⟨679, true, (29551/250000)⟩, ⟨357, true, (155847/1000000)⟩, ⟨289, true, (402223/1000000)⟩, ⟨128, true, (52301/125000)⟩, ⟨235, true, (98641/250000)⟩, ⟨34, true, (41993/100000)⟩, ⟨279, true, (40857/250000)⟩, ⟨379, true, (13779/100000)⟩, ⟨578, true, (132333/1000000)⟩, ⟨247, true, (161849/1000000)⟩, ⟨256, true, (125597/1000000)⟩, ⟨59, true, (2867/20000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨258, false, (51563029879/62500000000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨245, true, (2736671637/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 29, 32, 33, 34, 38, 40, 41, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [85, 15, 64], ⟨39, true, (174901/500000)⟩⟩, ⟨.polynomial 59, [83, 10, 61], ⟨14, true, (43959/125000)⟩⟩, ⟨.polynomial 60, [80, 20, 9], ⟨237, true, (296551/1000000)⟩⟩, ⟨.polynomial 61, [77, 74, 16], ⟨248, true, (88981/250000)⟩⟩, ⟨.polynomial 81, [77, 31, 14], ⟨259, true, (384297/1000000)⟩⟩, ⟨.polynomial 80, [27, 33, 15], ⟨359, true, (210753/500000)⟩⟩, ⟨.polynomial 68, [17, 65, 62], ⟨489, true, (44521/125000)⟩⟩, ⟨.polynomial 69, [65, 21, 15], ⟨156, true, (5462/15625)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (5462/15625)⟩, ⟨489, true, (44521/125000)⟩, ⟨359, true, (210753/500000)⟩, ⟨259, true, (384297/1000000)⟩, ⟨248, true, (88981/250000)⟩, ⟨237, true, (296551/1000000)⟩, ⟨14, true, (43959/125000)⟩, ⟨39, true, (174901/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 70, [22, 18, 29], ⟨569, true, (173971/500000)⟩⟩, ⟨.polynomial 86, [38, 19, 65], ⟨589, true, (176601/500000)⟩⟩, ⟨.polynomial 1, [12, 90, 10, 42, 59], ⟨15, true, (8793/62500)⟩⟩, ⟨.polynomial 3, [13, 79, 95, 81, 64], ⟨358, true, (30533/250000)⟩⟩, ⟨.polynomial 7, [14, 78, 97, 79, 63], ⟨356, true, (175969/1000000)⟩⟩, ⟨.polynomial 71, [13, 1, 97, 80, 65], ⟨138, true, (109681/500000)⟩⟩, ⟨.polynomial 8, [16, 87, 95, 39, 69], ⟨357, true, (155849/1000000)⟩⟩, ⟨.polynomial 9, [17, 72, 4, 9, 52], ⟨59, true, (35853/250000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (35853/250000)⟩, ⟨357, true, (155849/1000000)⟩, ⟨138, true, (109681/500000)⟩, ⟨356, true, (175969/1000000)⟩, ⟨358, true, (30533/250000)⟩, ⟨15, true, (8793/62500)⟩, ⟨589, true, (176601/500000)⟩, ⟨569, true, (173971/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 10, [16, 73, 96, 83, 63], ⟨139, true, (15631/125000)⟩⟩, ⟨.polynomial 87, [89, 7, 40, 74, 58], ⟨189, true, (93377/1000000)⟩⟩, ⟨.polynomial 14, [93, 103, 37, 108, 92, 18, 71], ⟨126, true, (71641/500000)⟩⟩, ⟨.polynomial 82, [50, 18, 10, 109, 14, 104, 71], ⟨269, true, (3997/31250)⟩⟩, ⟨.polynomial 72, [96, 99, 82, 108, 16, 37, 62], ⟨46, true, (183441/1000000)⟩⟩, ⟨.polynomial 83, [77, 96, 3, 51, 41, 17, 64], ⟨178, true, (14081/125000)⟩⟩, ⟨.polynomial 20, [92, 110, 105, 100, 24, 96, 75], ⟨256, true, (125599/1000000)⟩⟩, ⟨.polynomial 21, [49, 96, 93, 29, 106, 20, 75], ⟨247, true, (32381/200000)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (32381/200000)⟩, ⟨256, true, (125599/1000000)⟩, ⟨178, true, (14081/125000)⟩, ⟨46, true, (183441/1000000)⟩, ⟨269, true, (3997/31250)⟩, ⟨126, true, (71641/500000)⟩, ⟨189, true, (93377/1000000)⟩, ⟨139, true, (15631/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 74, [93, 95, 43, 101, 90, 20, 64], ⟨346, true, (71811/500000)⟩⟩, ⟨.polynomial 88, [21, 35, 18, 98, 48, 88, 68], ⟨578, true, (132397/1000000)⟩⟩, ⟨.polynomial 26, [14, 42, 29, 92, 110, 18, 78], ⟨168, true, (91109/500000)⟩⟩, ⟨.polynomial 84, [15, 42, 30, 91, 111, 18, 79], ⟨689, true, (18139/100000)⟩⟩, ⟨.polynomial 29, [30, 48, 17, 56, 28, 38, 65], ⟨79, true, (76001/500000)⟩⟩, ⟨.polynomial 30, [31, 85, 17, 0, 113, 39, 75], ⟨379, true, (68901/500000)⟩⟩, ⟨.polynomial 31, [105, 86, 54, 89, 26, 50, 66], ⟨279, true, (81743/500000)⟩⟩, ⟨.polynomial 33, [116, 10, 6], ⟨34, true, (420063/1000000)⟩⟩]
def state57 : List Endpoint := [⟨34, true, (420063/1000000)⟩, ⟨279, true, (81743/500000)⟩, ⟨379, true, (68901/500000)⟩, ⟨79, true, (76001/500000)⟩, ⟨689, true, (18139/100000)⟩, ⟨168, true, (91109/500000)⟩, ⟨578, true, (132397/1000000)⟩, ⟨346, true, (71811/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨34, true, (420063/1000000)⟩, ⟨279, true, (81743/500000)⟩, ⟨379, true, (68901/500000)⟩, ⟨79, true, (76001/500000)⟩, ⟨689, true, (18139/100000)⟩, ⟨168, true, (91109/500000)⟩, ⟨578, true, (132397/1000000)⟩, ⟨346, true, (71811/500000)⟩, ⟨247, true, (32381/200000)⟩, ⟨256, true, (125599/1000000)⟩, ⟨178, true, (14081/125000)⟩, ⟨269, true, (3997/31250)⟩, ⟨126, true, (71641/500000)⟩, ⟨139, true, (15631/125000)⟩, ⟨59, true, (35853/250000)⟩, ⟨357, true, (155849/1000000)⟩, ⟨138, true, (109681/500000)⟩, ⟨356, true, (175969/1000000)⟩, ⟨358, true, (30533/250000)⟩, ⟨489, true, (44521/125000)⟩, ⟨248, true, (88981/250000)⟩, ⟨14, true, (43959/125000)⟩, ⟨39, true, (174901/500000)⟩, ⟨13, true, (352029/1000000)⟩, ⟨25, true, (173673/500000)⟩, ⟨35, true, (142613/200000)⟩, ⟨137, true, (49321/250000)⟩, ⟨37, true, (350649/1000000)⟩, ⟨27, true, (80673/500000)⟩, ⟨17, true, (20709/125000)⟩, ⟨579, true, (127869/1000000)⟩, ⟨478, true, (21271/125000)⟩, ⟨347, true, (196479/1000000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨56, true, (355141/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨14, false, (376399/500000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 25, 28, 30, 31, 32, 33, 34, 36, 37, 38, 41, 42, 43, 44, 46, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 37, [82, 3, 60], ⟨49, true, (169001/500000)⟩⟩, ⟨.polynomial 38, [79, 76, 8], ⟨234, true, (164811/500000)⟩⟩, ⟨.polynomial 39, [80, 11, 19], ⟨235, true, (49321/125000)⟩⟩, ⟨.polynomial 45, [15, 75, 8], ⟨128, true, (837/2000)⟩⟩, ⟨.polynomial 85, [76, 15, 8], ⟨289, true, (201147/500000)⟩⟩, ⟨.polynomial 77, [37, 7, 65], ⟨349, true, (427281/1000000)⟩⟩, ⟨.polynomial 46, [21, 8, 36], ⟨359, true, (5269/12500)⟩⟩, ⟨.polynomial 47, [68, 38, 17], ⟨148, true, (46977/125000)⟩⟩]
def state58 : List Endpoint := [⟨148, true, (46977/125000)⟩, ⟨359, true, (5269/12500)⟩, ⟨349, true, (427281/1000000)⟩, ⟨289, true, (201147/500000)⟩, ⟨128, true, (837/2000)⟩, ⟨235, true, (49321/125000)⟩, ⟨234, true, (164811/500000)⟩, ⟨49, true, (169001/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 82, 89, 36, 33, 5], ⟨357, true, (3117/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [64, 81, 88, 97, 12, 10, 66], ⟨679, true, (7389/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 27, 44, 95, 90, 23, 68], ⟨169, true, (52997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 2, 92, 38, 91, 24, 69], ⟨179, true, (48201/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 78, 91, 97, 33, 82, 4], ⟨146, true, (391181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 74, 42, 95, 101, 88, 25], ⟨267, true, (99211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 21, 89, 92, 38, 39, 97], ⟨56, true, (7103/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 22, 90, 93, 104, 38, 36], ⟨16, true, (83029/500000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (83029/500000)⟩, ⟨56, true, (7103/20000)⟩, ⟨267, true, (99211/1000000)⟩, ⟨146, true, (391181/1000000)⟩, ⟨179, true, (48201/500000)⟩, ⟨169, true, (52997/500000)⟩, ⟨679, true, (7389/62500)⟩, ⟨357, true, (3117/20000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [62, 23, 91, 94, 102, 38, 15], ⟨69, true, (32763/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [62, 84, 29, 95, 37, 86, 9], ⟨468, true, (42493/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [61, 48, 19, 92, 16, 89, 12], ⟨347, true, (98251/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [62, 49, 20, 93, 39, 82, 38], ⟨478, true, (85107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 81, 46, 1, 13, 82, 78], ⟨579, true, (1998/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 81, 23, 2, 44, 42, 101], ⟨17, true, (20713/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 79, 82, 2, 9, 27, 11], ⟨167, true, (38681/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 33, 29, 82, 40, 90, 89], ⟨367, true, (104351/1000000)⟩⟩]
def state60 : List Endpoint := [⟨367, true, (104351/1000000)⟩, ⟨167, true, (38681/250000)⟩, ⟨17, true, (20713/125000)⟩, ⟨579, true, (1998/15625)⟩, ⟨478, true, (85107/500000)⟩, ⟨347, true, (98251/500000)⟩, ⟨468, true, (42493/250000)⟩, ⟨69, true, (32763/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [59, 81, 3, 30, 48, 111, 110], ⟨27, true, (40337/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [60, 82, 4, 31, 50, 109, 47], ⟨37, true, (350667/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 83, 5, 32, 94, 42, 39], ⟨137, true, (197297/1000000)⟩⟩, ⟨.polynomial 53, [52, 78], ⟨58, true, (224731/500000)⟩⟩, ⟨.polynomial 54, [4, 61], ⟨35, true, (71307/100000)⟩⟩, ⟨.polynomial 57, [114, 13, 96], ⟨13, true, (176029/500000)⟩⟩, ⟨.polynomial 58, [115, 13, 95], ⟨39, true, (69963/200000)⟩⟩, ⟨.polynomial 59, [113, 9, 92], ⟨14, true, (43963/125000)⟩⟩]
def state61 : List Endpoint := [⟨14, true, (43963/125000)⟩, ⟨39, true, (69963/200000)⟩, ⟨13, true, (176029/500000)⟩, ⟨35, true, (71307/100000)⟩, ⟨58, true, (224731/500000)⟩, ⟨137, true, (197297/1000000)⟩, ⟨37, true, (350667/1000000)⟩, ⟨27, true, (40337/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨14, true, (43963/125000)⟩, ⟨39, true, (69963/200000)⟩, ⟨13, true, (176029/500000)⟩, ⟨35, true, (71307/100000)⟩, ⟨58, true, (224731/500000)⟩, ⟨137, true, (197297/1000000)⟩, ⟨37, true, (350667/1000000)⟩, ⟨27, true, (40337/250000)⟩, ⟨367, true, (104351/1000000)⟩, ⟨167, true, (38681/250000)⟩, ⟨579, true, (1998/15625)⟩, ⟨478, true, (85107/500000)⟩, ⟨347, true, (98251/500000)⟩, ⟨468, true, (42493/250000)⟩, ⟨69, true, (32763/200000)⟩, ⟨16, true, (83029/500000)⟩, ⟨56, true, (7103/20000)⟩, ⟨267, true, (99211/1000000)⟩, ⟨146, true, (391181/1000000)⟩, ⟨179, true, (48201/500000)⟩, ⟨679, true, (7389/62500)⟩, ⟨357, true, (3117/20000)⟩, ⟨289, true, (201147/500000)⟩, ⟨128, true, (837/2000)⟩, ⟨34, true, (420063/1000000)⟩, ⟨279, true, (81743/500000)⟩, ⟨379, true, (68901/500000)⟩, ⟨578, true, (132397/1000000)⟩, ⟨247, true, (32381/200000)⟩, ⟨256, true, (125599/1000000)⟩, ⟨59, true, (35853/250000)⟩, ⟨358, true, (30533/250000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨15, false, (2575698357/3906250000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨13, false, (2575698357/3906250000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (133643495249/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 32, 33, 34, 38, 40, 41, 46, 50, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [75, 17, 8], ⟨237, true, (148281/500000)⟩⟩, ⟨.polynomial 61, [73, 70, 14], ⟨248, true, (88993/250000)⟩⟩, ⟨.polynomial 81, [73, 27, 12], ⟨259, true, (192179/500000)⟩⟩, ⟨.polynomial 80, [24, 29, 13], ⟨359, true, (105381/250000)⟩⟩, ⟨.polynomial 68, [15, 61, 58], ⟨489, true, (178107/500000)⟩⟩, ⟨.polynomial 69, [61, 37, 14], ⟨156, true, (349593/1000000)⟩⟩, ⟨.polynomial 70, [38, 16, 26], ⟨569, true, (69593/200000)⟩⟩, ⟨.polynomial 86, [34, 17, 61], ⟨589, true, (353269/1000000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (353269/1000000)⟩, ⟨569, true, (69593/200000)⟩, ⟨156, true, (349593/1000000)⟩, ⟨489, true, (178107/500000)⟩, ⟨359, true, (105381/250000)⟩, ⟨259, true, (192179/500000)⟩, ⟨248, true, (88993/250000)⟩, ⟨237, true, (148281/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 1, [11, 85, 10, 38, 55], ⟨15, true, (1759/12500)⟩⟩, ⟨.polynomial 7, [12, 73, 91, 74, 58], ⟨356, true, (17597/100000)⟩⟩, ⟨.polynomial 9, [13, 65, 1, 6, 47], ⟨59, true, (143431/1000000)⟩⟩, ⟨.polynomial 10, [13, 66, 88, 76, 57], ⟨139, true, (31263/250000)⟩⟩, ⟨.polynomial 87, [82, 4, 34, 67, 53], ⟨189, true, (46697/500000)⟩⟩, ⟨.polynomial 14, [86, 95, 31, 99, 85, 15, 64], ⟨126, true, (143297/1000000)⟩⟩, ⟨.polynomial 82, [43, 15, 7, 100, 11, 96, 64], ⟨269, true, (31979/250000)⟩⟩, ⟨.polynomial 83, [69, 88, 2, 43, 34, 13, 57], ⟨178, true, (112663/1000000)⟩⟩]
def state63 : List Endpoint := [⟨178, true, (112663/1000000)⟩, ⟨269, true, (31979/250000)⟩, ⟨126, true, (143297/1000000)⟩, ⟨189, true, (46697/500000)⟩, ⟨139, true, (31263/250000)⟩, ⟨59, true, (143431/1000000)⟩, ⟨356, true, (17597/100000)⟩, ⟨15, true, (1759/12500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 21, [40, 87, 84, 23, 96, 15, 66], ⟨247, true, (161923/1000000)⟩⟩, ⟨.polynomial 74, [84, 86, 35, 91, 81, 15, 57], ⟨346, true, (143639/1000000)⟩⟩, ⟨.polynomial 88, [16, 28, 13, 89, 40, 79, 60], ⟨578, true, (132417/1000000)⟩⟩, ⟨.polynomial 26, [50, 34, 23, 83, 100, 13, 69], ⟨168, true, (182231/1000000)⟩⟩, ⟨.polynomial 84, [51, 34, 24, 82, 101, 13, 70], ⟨689, true, (907/5000)⟩⟩, ⟨.polynomial 29, [24, 40, 12, 47, 23, 31, 58], ⟨79, true, (30403/200000)⟩⟩, ⟨.polynomial 30, [25, 76, 53, 0, 103, 32, 67], ⟨379, true, (27561/200000)⟩⟩, ⟨.polynomial 31, [96, 77, 46, 80, 21, 42, 59], ⟨279, true, (10219/62500)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (10219/62500)⟩, ⟨379, true, (27561/200000)⟩, ⟨79, true, (30403/200000)⟩, ⟨689, true, (907/5000)⟩, ⟨168, true, (182231/1000000)⟩, ⟨578, true, (132417/1000000)⟩, ⟨346, true, (143639/1000000)⟩, ⟨247, true, (161923/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [103, 2, 81], ⟨49, true, (67603/200000)⟩⟩, ⟨.polynomial 38, [100, 97, 7], ⟨234, true, (329639/1000000)⟩⟩, ⟨.polynomial 39, [101, 55, 16], ⟨235, true, (394569/1000000)⟩⟩, ⟨.polynomial 45, [13, 96, 7], ⟨128, true, (13079/31250)⟩⟩, ⟨.polynomial 85, [97, 13, 7], ⟨289, true, (100579/250000)⟩⟩, ⟨.polynomial 77, [41, 6, 86], ⟨349, true, (427307/1000000)⟩⟩, ⟨.polynomial 46, [51, 7, 40], ⟨359, true, (421527/1000000)⟩⟩, ⟨.polynomial 47, [89, 42, 15], ⟨148, true, (375877/1000000)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (375877/1000000)⟩, ⟨359, true, (421527/1000000)⟩, ⟨349, true, (427307/1000000)⟩, ⟨289, true, (100579/250000)⟩, ⟨128, true, (13079/31250)⟩, ⟨235, true, (394569/1000000)⟩, ⟨234, true, (329639/1000000)⟩, ⟨49, true, (67603/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨148, true, (375877/1000000)⟩, ⟨359, true, (421527/1000000)⟩, ⟨349, true, (427307/1000000)⟩, ⟨289, true, (100579/250000)⟩, ⟨128, true, (13079/31250)⟩, ⟨235, true, (394569/1000000)⟩, ⟨234, true, (329639/1000000)⟩, ⟨49, true, (67603/200000)⟩, ⟨279, true, (10219/62500)⟩, ⟨379, true, (27561/200000)⟩, ⟨79, true, (30403/200000)⟩, ⟨168, true, (182231/1000000)⟩, ⟨578, true, (132417/1000000)⟩, ⟨346, true, (143639/1000000)⟩, ⟨247, true, (161923/1000000)⟩, ⟨178, true, (112663/1000000)⟩, ⟨126, true, (143297/1000000)⟩, ⟨139, true, (31263/250000)⟩, ⟨59, true, (143431/1000000)⟩, ⟨356, true, (17597/100000)⟩, ⟨489, true, (178107/500000)⟩, ⟨248, true, (88993/250000)⟩, ⟨14, true, (43963/125000)⟩, ⟨39, true, (69963/200000)⟩, ⟨13, true, (176029/500000)⟩, ⟨35, true, (71307/100000)⟩, ⟨137, true, (197297/1000000)⟩, ⟨37, true, (350667/1000000)⟩, ⟨579, true, (1998/15625)⟩, ⟨56, true, (7103/20000)⟩, ⟨357, true, (3117/20000)⟩, ⟨256, true, (125599/1000000)⟩, ⟨358, true, (30533/250000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨489, false, (4310845777/6250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨349, false, (2567535943/3125000000)⟩, ⟨134, false, (35044761219/40000000000)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨38, false, (19082572793/40000000000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨28, false, (9548049991/20000000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 27, 30, 32, 33, 34, 35, 37, 38, 42, 48, 53, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [51, 67, 74, 81, 10, 8, 53], ⟨679, true, (11823/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 20, 30, 80, 76, 18, 55], ⟨169, true, (26499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 32, 78, 29, 77, 19, 56], ⟨179, true, (96403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 65, 77, 82, 25, 68, 3], ⟨146, true, (97803/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 17, 74, 77, 86, 28, 26], ⟨16, true, (166067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [50, 18, 75, 78, 85, 28, 12], ⟨69, true, (81909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [50, 69, 22, 79, 27, 70, 6], ⟨468, true, (169987/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [49, 35, 15, 76, 13, 73, 9], ⟨347, true, (196509/1000000)⟩⟩]
def state66 : List Endpoint := [⟨347, true, (196509/1000000)⟩, ⟨468, true, (169987/1000000)⟩, ⟨69, true, (81909/500000)⟩, ⟨16, true, (166067/1000000)⟩, ⟨146, true, (97803/250000)⟩, ⟨179, true, (96403/1000000)⟩, ⟨169, true, (26499/250000)⟩, ⟨679, true, (11823/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [50, 36, 16, 77, 29, 67, 28], ⟨478, true, (170229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 66, 35, 1, 10, 67, 63], ⟨579, true, (127873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 66, 19, 2, 34, 32, 85], ⟨17, true, (82857/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [47, 64, 67, 2, 7, 22, 9], ⟨167, true, (38683/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [47, 27, 24, 67, 31, 75, 74], ⟨367, true, (3261/31250)⟩⟩, ⟨.polynomial 53, [38, 61], ⟨58, true, (89893/200000)⟩⟩, ⟨.polynomial 54, [1, 47], ⟨35, true, (713071/1000000)⟩⟩, ⟨.polynomial 57, [94, 10, 78], ⟨13, true, (352067/1000000)⟩⟩]
def state67 : List Endpoint := [⟨13, true, (352067/1000000)⟩, ⟨35, true, (713071/1000000)⟩, ⟨58, true, (89893/200000)⟩, ⟨367, true, (3261/31250)⟩, ⟨167, true, (38683/250000)⟩, ⟨17, true, (82857/500000)⟩, ⟨579, true, (127873/1000000)⟩, ⟨478, true, (170229/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 58, [95, 10, 77], ⟨39, true, (174909/500000)⟩⟩, ⟨.polynomial 59, [94, 6, 74], ⟨14, true, (175857/500000)⟩⟩, ⟨.polynomial 61, [88, 85, 11], ⟨248, true, (355987/1000000)⟩⟩, ⟨.polynomial 81, [88, 27, 9], ⟨259, true, (384377/1000000)⟩⟩, ⟨.polynomial 80, [50, 29, 10], ⟨359, true, (52691/125000)⟩⟩, ⟨.polynomial 68, [12, 77, 74], ⟨489, true, (356229/1000000)⟩⟩, ⟨.polynomial 69, [77, 55, 10], ⟨156, true, (349601/1000000)⟩⟩, ⟨.polynomial 70, [56, 13, 22], ⟨569, true, (86993/250000)⟩⟩]
def state68 : List Endpoint := [⟨569, true, (86993/250000)⟩, ⟨156, true, (349601/1000000)⟩, ⟨489, true, (356229/1000000)⟩, ⟨359, true, (52691/125000)⟩, ⟨259, true, (384377/1000000)⟩, ⟨248, true, (355987/1000000)⟩, ⟨14, true, (175857/500000)⟩, ⟨39, true, (174909/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨569, true, (86993/250000)⟩, ⟨156, true, (349601/1000000)⟩, ⟨489, true, (356229/1000000)⟩, ⟨359, true, (52691/125000)⟩, ⟨259, true, (384377/1000000)⟩, ⟨248, true, (355987/1000000)⟩, ⟨14, true, (175857/500000)⟩, ⟨39, true, (174909/500000)⟩, ⟨13, true, (352067/1000000)⟩, ⟨35, true, (713071/1000000)⟩, ⟨58, true, (89893/200000)⟩, ⟨579, true, (127873/1000000)⟩, ⟨478, true, (170229/1000000)⟩, ⟨69, true, (81909/500000)⟩, ⟨16, true, (166067/1000000)⟩, ⟨146, true, (97803/250000)⟩, ⟨179, true, (96403/1000000)⟩, ⟨289, true, (100579/250000)⟩, ⟨128, true, (13079/31250)⟩, ⟨235, true, (394569/1000000)⟩, ⟨379, true, (27561/200000)⟩, ⟨578, true, (132417/1000000)⟩, ⟨247, true, (161923/1000000)⟩, ⟨59, true, (143431/1000000)⟩, ⟨356, true, (17597/100000)⟩, ⟨256, true, (125599/1000000)⟩, ⟨358, true, (30533/250000)⟩, ⟨567, true, (101869/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨158, false, (2573012591/3125000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨128, false, (82702813549/100000000000)⟩, ⟨259, false, (376187/500000)⟩, ⟨249, false, (87647/100000)⟩, ⟨123, false, (329689910613/500000000000)⟩, ⟨234, false, (2574247641/3906250000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨35, false, (13686/15625)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (530199/1000000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 18, 19, 20, 21, 27, 28, 29, 33, 36, 38, 42, 43, 55, 56, 57, 58, 59, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 86, [21, 11, 42], ⟨589, true, (35329/100000)⟩⟩, ⟨.polynomial 1, [10, 64, 9, 24, 39], ⟨15, true, (14073/100000)⟩⟩, ⟨.polynomial 9, [11, 45, 0, 5, 33], ⟨59, true, (143437/1000000)⟩⟩, ⟨.polynomial 87, [59, 2, 20, 46, 36], ⟨189, true, (93399/1000000)⟩⟩, ⟨.polynomial 14, [63, 71, 19, 74, 62, 12, 44], ⟨126, true, (143301/1000000)⟩⟩, ⟨.polynomial 82, [30, 12, 5, 75, 9, 72, 44], ⟨269, true, (127919/1000000)⟩⟩, ⟨.polynomial 83, [48, 65, 2, 28, 22, 11, 40], ⟨178, true, (28167/250000)⟩⟩, ⟨.polynomial 74, [60, 62, 22, 67, 58, 12, 39], ⟨346, true, (35911/250000)⟩⟩]
def state69 : List Endpoint := [⟨346, true, (35911/250000)⟩, ⟨178, true, (28167/250000)⟩, ⟨269, true, (127919/1000000)⟩, ⟨126, true, (143301/1000000)⟩, ⟨189, true, (93399/1000000)⟩, ⟨59, true, (143437/1000000)⟩, ⟨15, true, (14073/100000)⟩, ⟨589, true, (35329/100000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 88, [13, 19, 10, 65, 25, 56, 42], ⟨578, true, (16553/125000)⟩⟩, ⟨.polynomial 26, [35, 23, 19, 60, 75, 10, 48], ⟨168, true, (36447/200000)⟩⟩, ⟨.polynomial 84, [36, 23, 20, 59, 76, 10, 49], ⟨689, true, (181403/1000000)⟩⟩, ⟨.polynomial 29, [20, 27, 9, 31, 19, 22, 42], ⟨79, true, (7601/50000)⟩⟩, ⟨.polynomial 30, [21, 54, 38, 0, 78, 23, 49], ⟨379, true, (68903/500000)⟩⟩, ⟨.polynomial 31, [72, 55, 31, 58, 18, 29, 43], ⟨279, true, (16351/100000)⟩⟩, ⟨.polynomial 37, [79, 2, 59], ⟨49, true, (16901/50000)⟩⟩, ⟨.polynomial 45, [10, 70, 5], ⟨128, true, (52317/125000)⟩⟩]
def state70 : List Endpoint := [⟨128, true, (52317/125000)⟩, ⟨49, true, (16901/50000)⟩, ⟨279, true, (16351/100000)⟩, ⟨379, true, (68903/500000)⟩, ⟨79, true, (7601/50000)⟩, ⟨689, true, (181403/1000000)⟩, ⟨168, true, (36447/200000)⟩, ⟨578, true, (16553/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 85, [71, 10, 5], ⟨289, true, (201161/500000)⟩⟩, ⟨.polynomial 47, [63, 29, 10], ⟨148, true, (375897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [54, 10, 76, 79, 87, 26, 24], ⟨16, true, (166069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [55, 11, 77, 80, 87, 26, 4], ⟨69, true, (8191/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [55, 71, 15, 81, 25, 72, 2], ⟨468, true, (21249/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [54, 32, 7, 78, 26, 68, 23], ⟨478, true, (85117/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 15, 13, 66, 46, 73, 72], ⟨367, true, (104353/1000000)⟩⟩, ⟨.polynomial 54, [0, 50], ⟨35, true, (44567/62500)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (44567/62500)⟩, ⟨367, true, (104353/1000000)⟩, ⟨478, true, (85117/500000)⟩, ⟨468, true, (21249/125000)⟩, ⟨69, true, (8191/50000)⟩, ⟨16, true, (166069/1000000)⟩, ⟨148, true, (375897/1000000)⟩, ⟨289, true, (201161/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨35, true, (44567/62500)⟩, ⟨478, true, (85117/500000)⟩, ⟨468, true, (21249/125000)⟩, ⟨69, true, (8191/50000)⟩, ⟨16, true, (166069/1000000)⟩, ⟨289, true, (201161/500000)⟩, ⟨128, true, (52317/125000)⟩, ⟨379, true, (68903/500000)⟩, ⟨59, true, (143437/1000000)⟩, ⟨579, true, (127873/1000000)⟩, ⟨179, true, (96403/1000000)⟩, ⟨235, true, (394569/1000000)⟩, ⟨589, false, (21689621499/31250000000)⟩, ⟨148, false, (14989828153/20000000000)⟩, ⟨135, false, (13686/15625)⟩, ⟨249, false, (87647/100000)⟩, ⟨58, false, (874838624343/1000000000000)⟩, ⟨39, false, (830049141409/1000000000000)⟩, ⟨34, false, (12913488827/15625000000)⟩, ⟨25, false, (660955148351/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1939/15625)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (530199/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 2, 3, 4, 5, 7, 8, 11, 21, 35, 40, 43, 52, 54, 55, 58, 61, 62, 64, 65, 66, 67, 69, 70, 72, 73, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 90, 91] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 57, [38, 4, 26], ⟨13, true, (352069/1000000)⟩⟩, ⟨.polynomial 58, [39, 4, 26], ⟨39, true, (17491/50000)⟩⟩, ⟨.polynomial 61, [33, 31, 4], ⟨248, true, (44499/125000)⟩⟩, ⟨.polynomial 68, [4, 25, 23], ⟨489, true, (178117/500000)⟩⟩, ⟨.polynomial 1, [4, 39, 3, 12, 21], ⟨15, true, (140733/1000000)⟩⟩, ⟨.polynomial 3, [5, 32, 42, 33, 23], ⟨358, true, (122133/1000000)⟩⟩, ⟨.polynomial 8, [6, 36, 42, 17, 25], ⟨357, true, (155851/1000000)⟩⟩, ⟨.polynomial 88, [4, 16, 3, 37, 12, 31, 22], ⟨578, true, (66213/500000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (66213/500000)⟩, ⟨357, true, (155851/1000000)⟩, ⟨358, true, (122133/1000000)⟩, ⟨15, true, (140733/1000000)⟩, ⟨489, true, (178117/500000)⟩, ⟨248, true, (44499/125000)⟩, ⟨39, true, (17491/50000)⟩, ⟨13, true, (352069/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 29, [8, 18, 3, 15, 7, 17, 22], ⟨79, true, (152021/1000000)⟩⟩, ⟨.polynomial 30, [9, 29, 3, 0, 46, 18, 25], ⟨379, true, (137807/1000000)⟩⟩, ⟨.polynomial 31, [42, 30, 16, 32, 7, 20, 23], ⟨279, true, (20439/125000)⟩⟩, ⟨.polynomial 44, [41, 0, 20], ⟨259, true, (76877/200000)⟩⟩, ⟨.polynomial 46, [5, 2, 21], ⟨359, true, (421531/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [25, 33, 22, 5, 13, 50, 11], ⟨37, true, (175337/500000)⟩⟩]
def state73 : List Endpoint := [⟨37, true, (175337/500000)⟩, ⟨359, true, (421531/1000000)⟩, ⟨259, true, (76877/200000)⟩, ⟨279, true, (20439/125000)⟩, ⟨379, true, (137807/1000000)⟩, ⟨79, true, (152021/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-352069/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-44499/125000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-76877/200000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-421531/1000000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-20439/125000),[])]
def factor5 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-175337/500000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
def factor10 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor11 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-44567/62500),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (352069/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((352069/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (44499/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((44499/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (76877/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((76877/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (421531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((421531/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (20439/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((20439/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (175337/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((175337/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (44567/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((44567/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((61849/500000),(237097/500000)), ((123563/1000000),(92741/200000)), ((566431/1000000),(875391/1000000)), ((107071/200000),(875391/1000000)), ((107071/200000),(875391/1000000)), ((107071/200000),(438151/500000)), ((22101/62500),(645701/1000000)), ((61849/500000),(189737/500000)), ((11483/40000),(693183/1000000)), ((426333/1000000),(783091/1000000)), ((5893/8000),1), ((5167/40000),(234663/500000)), ((123563/1000000),(18159/40000)), ((706893/1000000),1)]

def box0 : Box := [((123601/1000000),(9489/20000)), ((12353/100000),(464521/1000000)), ((113119/200000),(13686/15625)), ((532709/1000000),(13686/15625)), ((530199/1000000),(13686/15625)), ((530199/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(189893/500000)), ((143521/500000),(173437/250000)), ((206113/500000),(783257/1000000)), ((73453/100000),1), ((7909/62500),(469739/1000000)), ((12353/100000),(454373/1000000)), ((702631/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(9489/20000)⟩, ⟨1,3,true,(532709/1000000)⟩, ⟨1,11,false,(469739/1000000)⟩, ⟨2,12,false,(491519/1000000)⟩, ⟨3,12,false,(454373/1000000)⟩, ⟨4,8,true,(143521/500000)⟩, ⟨5,9,false,(783257/1000000)⟩, ⟨6,7,false,(189893/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123601/1000000),(9489/20000)), ((12353/100000),(464521/1000000)), ((70759/125000),(437753/500000)), ((535049/1000000),(13686/15625)), ((532709/1000000),(13686/15625)), ((532709/1000000),(876399/1000000)), ((176693/500000),(646257/1000000)), ((123601/1000000),(189893/500000)), ((143521/500000),(173437/250000)), ((426061/1000000),(783257/1000000)), ((736097/1000000),1), ((32221/250000),(469739/1000000)), ((12353/100000),(454373/1000000)), ((702631/1000000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(426061/1000000)⟩, ⟨8,5,true,(532709/1000000)⟩, ⟨9,4,true,(532709/1000000)⟩, ⟨10,11,true,(32221/250000)⟩, ⟨11,2,true,(70759/125000)⟩, ⟨1,3,true,(535049/1000000)⟩, ⟨12,2,false,(437753/500000)⟩, ⟨12,10,true,(736097/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123601/1000000),(9489/20000)), ((12353/100000),(463983/1000000)), ((70759/125000),(437753/500000)), ((535049/1000000),(13686/15625)), ((532709/1000000),(13686/15625)), ((535049/1000000),(876399/1000000)), ((353459/1000000),(322921/500000)), ((61837/500000),(189893/500000)), ((143521/500000),(86703/125000)), ((53277/125000),(783257/1000000)), ((736097/1000000),1), ((32221/250000),(469739/1000000)), ((12353/100000),(454373/1000000)), ((704787/1000000),1)]
def cutGroup2 : List Cut := [⟨13,13,true,(704787/1000000)⟩, ⟨14,7,true,(61837/500000)⟩, ⟨15,6,false,(322921/500000)⟩, ⟨16,1,false,(463983/1000000)⟩, ⟨16,6,true,(353459/1000000)⟩, ⟨17,8,false,(86703/125000)⟩, ⟨7,9,true,(53277/125000)⟩, ⟨8,5,true,(535049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61837/500000),(9489/20000)), ((123563/1000000),(463983/1000000)), ((70759/125000),(437753/500000)), ((535049/1000000),(437753/500000)), ((535049/1000000),(437753/500000)), ((535049/1000000),(438163/500000)), ((353459/1000000),(322921/500000)), ((61837/500000),(189893/500000)), ((143521/500000),(86703/125000)), ((53277/125000),(783257/1000000)), ((736097/1000000),1), ((5167/40000),(469739/1000000)), ((123563/1000000),(454373/1000000)), ((704787/1000000),1)]
def cutGroup3 : List Cut := [⟨18,4,false,(437753/500000)⟩, ⟨19,0,true,(61837/500000)⟩, ⟨20,5,false,(438163/500000)⟩, ⟨21,12,true,(123563/1000000)⟩, ⟨22,1,true,(123563/1000000)⟩, ⟨9,3,false,(437753/500000)⟩, ⟨9,4,true,(535049/1000000)⟩, ⟨10,11,true,(5167/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61837/500000),(237097/500000)), ((123563/1000000),(463983/1000000)), ((566431/1000000),(875391/1000000)), ((107071/200000),(437753/500000)), ((535049/1000000),(437753/500000)), ((535049/1000000),(438163/500000)), ((353459/1000000),(322921/500000)), ((61837/500000),(189893/500000)), ((143521/500000),(86703/125000)), ((53277/125000),(783257/1000000)), ((5893/8000),1), ((5167/40000),(234663/500000)), ((123563/1000000),(18159/40000)), ((706893/1000000),1)]
def cutGroup4 : List Cut := [⟨11,2,true,(566431/1000000)⟩, ⟨0,0,false,(237097/500000)⟩, ⟨1,3,true,(107071/200000)⟩, ⟨1,11,false,(234663/500000)⟩, ⟨12,2,false,(875391/1000000)⟩, ⟨12,10,true,(5893/8000)⟩, ⟨3,12,false,(18159/40000)⟩, ⟨13,13,true,(706893/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61837/500000),(237097/500000)), ((123563/1000000),(92741/200000)), ((566431/1000000),(875391/1000000)), ((107071/200000),(437753/500000)), ((535049/1000000),(437753/500000)), ((535049/1000000),(438163/500000)), ((22101/62500),(645701/1000000)), ((61849/500000),(189737/500000)), ((11483/40000),(693183/1000000)), ((53277/125000),(783091/1000000)), ((5893/8000),1), ((5167/40000),(234663/500000)), ((123563/1000000),(18159/40000)), ((706893/1000000),1)]
def cutGroup5 : List Cut := [⟨14,7,true,(61849/500000)⟩, ⟨15,6,false,(645701/1000000)⟩, ⟨4,8,true,(11483/40000)⟩, ⟨5,9,false,(783091/1000000)⟩, ⟨6,7,false,(189737/500000)⟩, ⟨16,1,false,(92741/200000)⟩, ⟨16,6,true,(22101/62500)⟩, ⟨17,8,false,(693183/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨7,9,true,(426333/1000000)⟩, ⟨8,5,true,(107071/200000)⟩, ⟨18,4,false,(875391/1000000)⟩, ⟨19,0,true,(61849/500000)⟩, ⟨20,5,false,(438151/500000)⟩, ⟨9,3,false,(875391/1000000)⟩, ⟨9,4,true,(107071/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact coordinate_bounds p hbox hs hstate73


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-94232153899/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1126389669/12500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((464635189/10000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-8582304301/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((2984457237/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-155881/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-145890664887/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-18099233/62500000000))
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

def seeds : List Endpoint := [⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨139, false, (16244595933/25000000000)⟩, ⟨359, false, (187957/250000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨125, false, (206116566293/250000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨248, false, (81751414049/125000000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨237, false, (147187435087/250000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨235, false, (187957/250000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨45, false, (131183873353/200000000000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (30899567573/100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨349, true, (313692392517/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (330307489149/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (171473160101/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (356873286167/1000000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (691234388263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((691234388263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (41010565819/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((41010565819/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (686830207767/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((686830207767/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (5971647477/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((5971647477/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (16244595933/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((16244595933/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187957/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187957/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875391/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875391/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (205312915347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((205312915347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (875785981359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((875785981359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12906481633/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12906481633/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (187957/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((187957/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2058109421/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2058109421/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (206116566293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((206116566293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (81751414049/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((81751414049/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (876189434107/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((876189434107/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (147187435087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((147187435087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (82353547507/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((82353547507/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187957/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187957/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (164535866187/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((164535866187/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174673972133/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174673972133/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (164705692041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((164705692041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (188151/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((188151/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (131183873353/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((131183873353/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51453917727/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51453917727/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (117859153473/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((117859153473/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (164705692041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((164705692041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875391/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875391/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (825398243027/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((825398243027/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (118398123829/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((118398123829/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (164731007771/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((164731007771/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (30899567573/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-30899567573/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (24837141681/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-24837141681/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (67399879881/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-67399879881/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (313692392517/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-313692392517/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (107071/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-107071/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124609/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124609/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (330307489149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-330307489149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107071/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107071/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (87954390387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-87954390387/500000000000))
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (171473160101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-171473160101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (356873286167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-356873286167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 1 6
def clause : Clause := [[(-1,[124, 36]), (-1,[146, 23]), (1,[126, 34]), (-1,[246, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 8 3 4 1 6
def clause : Clause := [[(-1,[134, 268]), (-1,[146, 238]), (-1,[136, 248]), (1,[346, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (-1,[179, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [27, 83, 76], ⟨357, false, (503391/1000000)⟩⟩, ⟨.polynomial 1, [87, 73, 86, 75, 25], ⟨15, true, (21983/200000)⟩⟩, ⟨.polynomial 2, [93, 64, 91, 66, 11], ⟨24, true, (212237/1000000)⟩⟩, ⟨.polynomial 3, [89, 58, 85, 60, 31], ⟨358, true, (24063/200000)⟩⟩, ⟨.polynomial 4, [91, 55, 88, 60, 30], ⟨346, true, (125947/1000000)⟩⟩, ⟨.polynomial 5, [90, 60, 87, 61, 33], ⟨138, true, (42479/200000)⟩⟩, ⟨.polynomial 6, [88, 60, 87, 61, 34], ⟨389, true, (137469/1000000)⟩⟩, ⟨.polynomial 7, [93, 58, 91, 60, 33], ⟨356, true, (174079/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (174079/1000000)⟩, ⟨389, true, (137469/1000000)⟩, ⟨138, true, (42479/200000)⟩, ⟨346, true, (125947/1000000)⟩, ⟨358, true, (24063/200000)⟩, ⟨24, true, (212237/1000000)⟩, ⟨15, true, (21983/200000)⟩, ⟨357, false, (503391/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 68, 84, 78, 38], ⟨357, true, (8583/62500)⟩⟩, ⟨.polynomial 9, [95, 44, 7, 61, 15], ⟨59, true, (2719/25000)⟩⟩, ⟨.polynomial 10, [95, 45, 82, 63, 14], ⟨15, true, (7319/62500)⟩⟩, ⟨.polynomial 10, [96, 46, 83, 64, 32], ⟨139, true, (115497/1000000)⟩⟩, ⟨.polynomial 11, [95, 72, 88, 80, 11], ⟨27, true, (6443/62500)⟩⟩, ⟨.polynomial 12, [78, 95, 58, 106, 75, 99, 41], ⟨258, true, (304523/1000000)⟩⟩, ⟨.polynomial 13, [78, 98, 57, 107, 77, 99, 42], ⟨126, true, (123191/1000000)⟩⟩, ⟨.polynomial 14, [79, 97, 56, 108, 77, 100, 43], ⟨128, true, (153351/500000)⟩⟩]
def state1 : List Endpoint := [⟨128, true, (153351/500000)⟩, ⟨126, true, (123191/1000000)⟩, ⟨258, true, (304523/1000000)⟩, ⟨27, true, (6443/62500)⟩, ⟨139, true, (115497/1000000)⟩, ⟨15, true, (7319/62500)⟩, ⟨59, true, (2719/25000)⟩, ⟨357, true, (8583/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [64, 6, 47, 102, 9, 92, 36], ⟨379, true, (100119/1000000)⟩⟩, ⟨.polynomial 16, [102, 80, 68, 14, 101, 81, 36], ⟨16, true, (18133/125000)⟩⟩, ⟨.polynomial 17, [102, 79, 67, 15, 99, 81, 37], ⟨69, true, (116089/1000000)⟩⟩, ⟨.polynomial 18, [50, 84, 58, 79, 59, 5, 29], ⟨478, true, (4697/50000)⟩⟩, ⟨.polynomial 19, [77, 110, 100, 89, 106, 83, 48], ⟨256, true, (12367/100000)⟩⟩, ⟨.polynomial 20, [108, 81, 78, 8, 101, 89, 48], ⟨247, true, (141509/1000000)⟩⟩, ⟨.polynomial 21, [19, 14, 85, 108, 112, 79, 40], ⟨46, true, (75201/500000)⟩⟩, ⟨.polynomial 22, [54, 76, 55, 14, 56, 19, 28], ⟨178, true, (12321/125000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (12321/125000)⟩, ⟨46, true, (75201/500000)⟩, ⟨247, true, (141509/1000000)⟩, ⟨256, true, (12367/100000)⟩, ⟨478, true, (4697/50000)⟩, ⟨69, true, (116089/1000000)⟩, ⟨16, true, (18133/125000)⟩, ⟨379, true, (100119/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [87, 18, 82, 80, 86, 75, 41], ⟨468, true, (28987/200000)⟩⟩, ⟨.polynomial 24, [117, 8, 85, 106, 101, 91, 30], ⟨27, true, (106177/1000000)⟩⟩, ⟨.polynomial 25, [22, 8, 101, 77, 108, 64, 53], ⟨168, true, (145293/1000000)⟩⟩, ⟨.polynomial 26, [113, 3, 23, 100, 109, 64, 47], ⟨137, true, (24169/200000)⟩⟩, ⟨.polynomial 27, [85, 99, 108, 78, 114, 3, 56], ⟨568, true, (83669/500000)⟩⟩, ⟨.polynomial 28, [115, 62, 18, 12, 114, 63, 35], ⟨79, true, (116763/1000000)⟩⟩, ⟨.polynomial 29, [116, 61, 26, 0, 112, 64, 50], ⟨379, true, (59847/500000)⟩⟩, ⟨.polynomial 30, [95, 62, 15, 71, 93, 64, 34], ⟨279, true, (139671/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (139671/1000000)⟩, ⟨379, true, (59847/500000)⟩, ⟨79, true, (116763/1000000)⟩, ⟨568, true, (83669/500000)⟩, ⟨137, true, (24169/200000)⟩, ⟨168, true, (145293/1000000)⟩, ⟨27, true, (106177/1000000)⟩, ⟨468, true, (28987/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (139671/1000000)⟩, ⟨379, true, (59847/500000)⟩, ⟨79, true, (116763/1000000)⟩, ⟨568, true, (83669/500000)⟩, ⟨137, true, (24169/200000)⟩, ⟨168, true, (145293/1000000)⟩, ⟨27, true, (106177/1000000)⟩, ⟨468, true, (28987/200000)⟩, ⟨178, true, (12321/125000)⟩, ⟨46, true, (75201/500000)⟩, ⟨247, true, (141509/1000000)⟩, ⟨256, true, (12367/100000)⟩, ⟨478, true, (4697/50000)⟩, ⟨69, true, (116089/1000000)⟩, ⟨16, true, (18133/125000)⟩, ⟨126, true, (123191/1000000)⟩, ⟨139, true, (115497/1000000)⟩, ⟨357, true, (8583/62500)⟩, ⟨356, true, (174079/1000000)⟩, ⟨138, true, (42479/200000)⟩, ⟨346, true, (125947/1000000)⟩, ⟨358, true, (24063/200000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨125, false, (206116566293/250000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨248, false, (81751414049/125000000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨237, false, (147187435087/250000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨45, false, (131183873353/200000000000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (30899567573/100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 23, 24, 26, 27, 28, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 72, 74, 76, 77, 78, 79, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 95, 96, 97, 99, 101, 103, 104, 108, 109, 110, 111, 112, 114, 115, 116, 118, 120, 121, 122, 123, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [6, 79, 71], ⟨25, true, (292177/1000000)⟩⟩, ⟨.polynomial 32, [87, 10, 21], ⟨34, true, (369349/1000000)⟩⟩, ⟨.polynomial 33, [48, 81, 19], ⟨37, false, (645063/1000000)⟩⟩, ⟨.polynomial 34, [89, 17, 67], ⟨13, true, (41383/125000)⟩⟩, ⟨.polynomial 35, [90, 17, 66], ⟨39, true, (302089/1000000)⟩⟩, ⟨.polynomial 36, [86, 7, 61], ⟨49, true, (302763/1000000)⟩⟩, ⟨.polynomial 37, [82, 78, 26], ⟨234, true, (311947/1000000)⟩⟩, ⟨.polynomial 38, [83, 18, 25], ⟨235, true, (390749/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (390749/1000000)⟩, ⟨234, true, (311947/1000000)⟩, ⟨49, true, (302763/1000000)⟩, ⟨39, true, (302089/1000000)⟩, ⟨13, true, (41383/125000)⟩, ⟨37, false, (645063/1000000)⟩, ⟨34, true, (369349/1000000)⟩, ⟨25, true, (292177/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [84, 23, 72], ⟨123, true, (309191/1000000)⟩⟩, ⟨.polynomial 40, [81, 78, 16], ⟨248, true, (66187/200000)⟩⟩, ⟨.polynomial 41, [20, 10, 66], ⟨249, true, (18709/50000)⟩⟩, ⟨.polynomial 42, [22, 80, 14], ⟨258, true, (48001/125000)⟩⟩, ⟨.polynomial 43, [83, 12, 64], ⟨259, true, (325671/1000000)⟩⟩, ⟨.polynomial 44, [28, 82, 18], ⟨128, true, (90371/250000)⟩⟩, ⟨.polynomial 45, [31, 15, 66], ⟨359, true, (175011/500000)⟩⟩, ⟨.polynomial 46, [72, 27, 23], ⟨148, true, (71377/250000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (71377/250000)⟩, ⟨359, true, (175011/500000)⟩, ⟨128, true, (90371/250000)⟩, ⟨259, true, (325671/1000000)⟩, ⟨258, true, (48001/125000)⟩, ⟨249, true, (18709/50000)⟩, ⟨248, true, (66187/200000)⟩, ⟨123, true, (309191/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [28, 72, 66], ⟨489, true, (13997/50000)⟩⟩, ⟨.polynomial 48, [4, 66], ⟨59, true, (115903/1000000)⟩⟩, ⟨.polynomial 49, [105, 62], ⟨58, true, (187089/500000)⟩⟩, ⟨.polynomial 50, [15, 16], ⟨17, true, (30577/250000)⟩⟩, ⟨.polynomial 51, [11, 56], ⟨127, true, (131247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 92, 100, 27, 108, 13], ⟨357, true, (1531/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 93, 101, 28, 3, 10], ⟨578, true, (107009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [71, 92, 100, 113, 17, 12, 6], ⟨469, true, (302927/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (302927/1000000)⟩, ⟨578, true, (107009/1000000)⟩, ⟨357, true, (1531/10000)⟩, ⟨127, true, (131247/1000000)⟩, ⟨17, true, (30577/250000)⟩, ⟨58, true, (187089/500000)⟩, ⟨59, true, (115903/1000000)⟩, ⟨489, true, (13997/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [72, 93, 101, 114, 26, 24, 74], ⟨679, true, (106831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 43, 105, 111, 103, 41, 78], ⟨169, true, (10017/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 4, 105, 111, 104, 42, 79], ⟨179, true, (9539/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [72, 91, 41, 113, 25, 94], ⟨346, true, (31927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 92, 42, 114, 111, 96, 89], ⟨456, true, (36533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 92, 106, 115, 111, 96, 13], ⟨146, true, (165427/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [72, 90, 109, 111, 120, 102, 41], ⟨267, true, (24337/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [73, 91, 110, 112, 120, 21, 19], ⟨278, true, (75313/250000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (75313/250000)⟩, ⟨267, true, (24337/250000)⟩, ⟨146, true, (165427/500000)⟩, ⟨456, true, (36533/250000)⟩, ⟨346, true, (31927/250000)⟩, ⟨179, true, (9539/100000)⟩, ⟨169, true, (10017/100000)⟩, ⟨679, true, (106831/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [73, 89, 12, 113, 116, 98, 51], ⟨378, true, (130737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 5, 105, 109, 32, 120, 116], ⟨56, true, (340199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [72, 6, 106, 110, 125, 30, 116], ⟨16, true, (152923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 7, 107, 111, 123, 30, 29], ⟨69, true, (76093/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 8, 108, 112, 107, 14, 96], ⟨567, true, (25373/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [74, 101, 52, 113, 27, 103, 21], ⟨468, true, (153761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [75, 102, 53, 114, 26, 59, 92], ⟨568, true, (184171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 103, 54, 115, 7, 6, 47], ⟨678, true, (133193/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (133193/1000000)⟩, ⟨568, true, (184171/1000000)⟩, ⟨468, true, (153761/1000000)⟩, ⟨567, true, (25373/250000)⟩, ⟨69, true, (76093/500000)⟩, ⟨16, true, (152923/1000000)⟩, ⟨56, true, (340199/1000000)⟩, ⟨378, true, (130737/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 97, 19, 50, 27, 98, 93], ⟨579, true, (1839/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 2,1, true⟩, [75, 3, 110, 113, 114, 27], ⟨126, true, (127529/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [74, 97, 21, 113, 35, 110, 109], ⟨347, true, (192073/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [73, 2, 43, 114, 115, 14, 19], ⟨467, true, (64419/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [74, 3, 44, 115, 34, 103, 27], ⟨478, true, (38343/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 102, 49, 2, 30, 103, 98], ⟨579, true, (120293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 102, 47, 3, 42, 128, 124], ⟨17, true, (147067/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [71, 97, 103, 2, 120, 33, 117], ⟨127, true, (757/4000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (757/4000)⟩, ⟨17, true, (147067/1000000)⟩, ⟨579, true, (120293/1000000)⟩, ⟨478, true, (38343/250000)⟩, ⟨467, true, (64419/500000)⟩, ⟨347, true, (192073/1000000)⟩, ⟨126, true, (127529/1000000)⟩, ⟨579, true, (1839/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (757/4000)⟩, ⟨17, true, (147067/1000000)⟩, ⟨579, true, (120293/1000000)⟩, ⟨478, true, (38343/250000)⟩, ⟨467, true, (64419/500000)⟩, ⟨347, true, (192073/1000000)⟩, ⟨126, true, (127529/1000000)⟩, ⟨678, true, (133193/1000000)⟩, ⟨568, true, (184171/1000000)⟩, ⟨468, true, (153761/1000000)⟩, ⟨567, true, (25373/250000)⟩, ⟨69, true, (76093/500000)⟩, ⟨16, true, (152923/1000000)⟩, ⟨56, true, (340199/1000000)⟩, ⟨267, true, (24337/250000)⟩, ⟨146, true, (165427/500000)⟩, ⟨346, true, (31927/250000)⟩, ⟨179, true, (9539/100000)⟩, ⟨169, true, (10017/100000)⟩, ⟨679, true, (106831/1000000)⟩, ⟨578, true, (107009/1000000)⟩, ⟨59, true, (115903/1000000)⟩, ⟨235, true, (390749/1000000)⟩, ⟨39, true, (302089/1000000)⟩, ⟨25, true, (292177/1000000)⟩, ⟨379, true, (59847/500000)⟩, ⟨168, true, (145293/1000000)⟩, ⟨178, true, (12321/125000)⟩, ⟨46, true, (75201/500000)⟩, ⟨247, true, (141509/1000000)⟩, ⟨256, true, (12367/100000)⟩, ⟨139, true, (115497/1000000)⟩, ⟨356, true, (174079/1000000)⟩, ⟨138, true, (42479/200000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨125, false, (206116566293/250000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 25, 30, 40, 43, 47, 49, 53, 56, 57, 58, 59, 64, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 131, 132, 134, 135, 136, 137, 138, 139, 140] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [36, 59, 63, 3, 15, 26, 18], ⟨167, true, (27503/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [35, 60, 3, 21, 25, 94, 93], ⟨27, true, (76083/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 61, 4, 22, 93, 91, 25], ⟨37, true, (338409/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [37, 62, 5, 23, 75, 36, 34], ⟨137, true, (37873/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 63, 6, 24, 36, 74, 73], ⟨367, true, (25977/250000)⟩⟩, ⟨.polynomial 52, [96, 58], ⟨58, true, (440471/1000000)⟩⟩, ⟨.polynomial 53, [1, 16], ⟨35, true, (2849/4000)⟩⟩, ⟨.polynomial 54, [5, 93, 85], ⟨25, true, (169083/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (169083/500000)⟩, ⟨35, true, (2849/4000)⟩, ⟨58, true, (440471/1000000)⟩, ⟨367, true, (25977/250000)⟩, ⟨137, true, (37873/200000)⟩, ⟨37, true, (338409/1000000)⟩, ⟨27, true, (76083/500000)⟩, ⟨167, true, (27503/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [98, 36, 24], ⟨34, true, (37111/100000)⟩⟩, ⟨.polynomial 56, [99, 21, 80], ⟨13, true, (338923/1000000)⟩⟩, ⟨.polynomial 57, [100, 21, 79], ⟨39, true, (169093/500000)⟩⟩, ⟨.polynomial 58, [98, 12, 75], ⟨14, true, (333067/1000000)⟩⟩, ⟨.polynomial 59, [95, 26, 7], ⟨237, true, (18391/62500)⟩⟩, ⟨.polynomial 60, [92, 89, 22], ⟨248, true, (339761/1000000)⟩⟩, ⟨.polynomial 61, [44, 90, 22], ⟨258, true, (400841/1000000)⟩⟩, ⟨.polynomial 62, [21, 91, 41], ⟨128, true, (182911/500000)⟩⟩]
def state11 : List Endpoint := [⟨128, true, (182911/500000)⟩, ⟨258, true, (400841/1000000)⟩, ⟨248, true, (339761/1000000)⟩, ⟨237, true, (18391/62500)⟩, ⟨14, true, (333067/1000000)⟩, ⟨39, true, (169093/500000)⟩, ⟨13, true, (338923/1000000)⟩, ⟨34, true, (37111/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [30, 92, 23], ⟨278, true, (323541/1000000)⟩⟩, ⟨.polynomial 64, [81, 21, 16], ⟨146, true, (359353/1000000)⟩⟩, ⟨.polynomial 65, [82, 21, 45], ⟨148, true, (17247/50000)⟩⟩, ⟨.polynomial 66, [22, 82, 78], ⟨489, true, (84843/250000)⟩⟩, ⟨.polynomial 67, [82, 30, 19], ⟨156, true, (332007/1000000)⟩⟩, ⟨.polynomial 68, [31, 23, 40], ⟨569, true, (41077/125000)⟩⟩, ⟨.polynomial 1, [15, 107, 12, 43, 74], ⟨15, true, (64087/500000)⟩⟩, ⟨.polynomial 2, [118, 9, 116, 103, 64], ⟨24, true, (109539/500000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (109539/500000)⟩, ⟨15, true, (64087/500000)⟩, ⟨569, true, (41077/125000)⟩, ⟨156, true, (332007/1000000)⟩, ⟨489, true, (84843/250000)⟩, ⟨148, true, (17247/50000)⟩, ⟨146, true, (359353/1000000)⟩, ⟨278, true, (323541/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [17, 97, 113, 99, 80], ⟨358, true, (122371/1000000)⟩⟩, ⟨.polynomial 7, [18, 96, 115, 97, 79], ⟨356, true, (35331/200000)⟩⟩, ⟨.polynomial 69, [16, 1, 115, 98, 81], ⟨138, true, (54807/250000)⟩⟩, ⟨.polynomial 8, [20, 105, 113, 49, 85], ⟨357, true, (38919/250000)⟩⟩, ⟨.polynomial 10, [18, 89, 113, 100, 78], ⟨139, true, (30989/250000)⟩⟩, ⟨.polynomial 13, [109, 119, 11, 125, 108, 19, 85], ⟨126, true, (34749/250000)⟩⟩, ⟨.polynomial 70, [111, 114, 96, 124, 16, 43, 73], ⟨46, true, (170781/1000000)⟩⟩, ⟨.polynomial 16, [21, 110, 102, 7, 121, 111, 79], ⟨16, true, (77249/500000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (77249/500000)⟩, ⟨46, true, (170781/1000000)⟩, ⟨126, true, (34749/250000)⟩, ⟨139, true, (30989/250000)⟩, ⟨357, true, (38919/250000)⟩, ⟨138, true, (54807/250000)⟩, ⟨356, true, (35331/200000)⟩, ⟨358, true, (122371/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [91, 112, 92, 61, 49, 18, 77], ⟨178, true, (54401/500000)⟩⟩, ⟨.polynomial 19, [108, 127, 121, 116, 26, 112, 89], ⟨256, true, (125727/1000000)⟩⟩, ⟨.polynomial 20, [25, 112, 109, 32, 122, 21, 89], ⟨247, true, (15487/100000)⟩⟩, ⟨.polynomial 72, [109, 111, 17, 117, 106, 21, 76], ⟨346, true, (138987/1000000)⟩⟩, ⟨.polynomial 23, [115, 9, 112, 110, 22, 107, 83], ⟨468, true, (154477/1000000)⟩⟩, ⟨.polynomial 73, [115, 18, 20, 105, 22, 101, 83], ⟨578, true, (62507/500000)⟩⟩, ⟨.polynomial 25, [13, 6, 32, 109, 127, 17, 93], ⟨168, true, (174207/1000000)⟩⟩, ⟨.polynomial 28, [32, 56, 16, 64, 29, 41, 77], ⟨79, true, (141711/1000000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (141711/1000000)⟩, ⟨168, true, (174207/1000000)⟩, ⟨578, true, (62507/500000)⟩, ⟨468, true, (154477/1000000)⟩, ⟨346, true, (138987/1000000)⟩, ⟨247, true, (15487/100000)⟩, ⟨256, true, (125727/1000000)⟩, ⟨178, true, (54401/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨79, true, (141711/1000000)⟩, ⟨168, true, (174207/1000000)⟩, ⟨578, true, (62507/500000)⟩, ⟨468, true, (154477/1000000)⟩, ⟨346, true, (138987/1000000)⟩, ⟨247, true, (15487/100000)⟩, ⟨256, true, (125727/1000000)⟩, ⟨178, true, (54401/500000)⟩, ⟨16, true, (77249/500000)⟩, ⟨46, true, (170781/1000000)⟩, ⟨126, true, (34749/250000)⟩, ⟨139, true, (30989/250000)⟩, ⟨357, true, (38919/250000)⟩, ⟨138, true, (54807/250000)⟩, ⟨356, true, (35331/200000)⟩, ⟨358, true, (122371/1000000)⟩, ⟨569, true, (41077/125000)⟩, ⟨489, true, (84843/250000)⟩, ⟨278, true, (323541/1000000)⟩, ⟨128, true, (182911/500000)⟩, ⟨248, true, (339761/1000000)⟩, ⟨14, true, (333067/1000000)⟩, ⟨39, true, (169093/500000)⟩, ⟨25, true, (169083/500000)⟩, ⟨35, true, (2849/4000)⟩, ⟨58, true, (440471/1000000)⟩, ⟨137, true, (37873/200000)⟩, ⟨37, true, (338409/1000000)⟩, ⟨27, true, (76083/500000)⟩, ⟨127, true, (757/4000)⟩, ⟨17, true, (147067/1000000)⟩, ⟨579, true, (120293/1000000)⟩, ⟨478, true, (38343/250000)⟩, ⟨347, true, (192073/1000000)⟩, ⟨56, true, (340199/1000000)⟩, ⟨179, true, (9539/100000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨125, false, (206116566293/250000000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 23, 24, 26, 28, 29, 32, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 53, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [24, 61, 15, 0, 91, 31, 51], ⟨379, true, (67063/500000)⟩⟩, ⟨.polynomial 30, [83, 62, 20, 66, 21, 36, 40], ⟨279, true, (77847/500000)⟩⟩, ⟨.polynomial 32, [94, 11, 6], ⟨34, true, (25173/62500)⟩⟩, ⟨.polynomial 74, [60, 95, 17], ⟨56, false, (75717/125000)⟩⟩, ⟨.polynomial 34, [96, 12, 77], ⟨13, true, (170249/500000)⟩⟩, ⟨.polynomial 36, [94, 5, 70], ⟨49, true, (327711/1000000)⟩⟩, ⟨.polynomial 37, [91, 87, 10], ⟨234, true, (324987/1000000)⟩⟩, ⟨.polynomial 38, [92, 13, 21], ⟨235, true, (197691/500000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (197691/500000)⟩, ⟨234, true, (324987/1000000)⟩, ⟨49, true, (327711/1000000)⟩, ⟨13, true, (170249/500000)⟩, ⟨56, false, (75717/125000)⟩, ⟨34, true, (25173/62500)⟩, ⟨279, true, (77847/500000)⟩, ⟨379, true, (67063/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [89, 86, 11], ⟨248, true, (340477/1000000)⟩⟩, ⟨.polynomial 43, [89, 7, 40], ⟨259, true, (368987/1000000)⟩⟩, ⟨.polynomial 44, [20, 88, 11], ⟨128, true, (406203/1000000)⟩⟩, ⟨.polynomial 75, [44, 10, 76], ⟨349, true, (419199/1000000)⟩⟩, ⟨.polynomial 45, [24, 11, 43], ⟨359, true, (82019/200000)⟩⟩, ⟨.polynomial 46, [79, 45, 20], ⟨148, true, (177587/500000)⟩⟩, ⟨.polynomial 76, [78, 16, 21], ⟨158, true, (10213/31250)⟩⟩, ⟨.polynomial 77, [31, 11], ⟨59, true, (33509/250000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (33509/250000)⟩, ⟨158, true, (10213/31250)⟩, ⟨148, true, (177587/500000)⟩, ⟨359, true, (82019/200000)⟩, ⟨349, true, (419199/1000000)⟩, ⟨128, true, (406203/1000000)⟩, ⟨259, true, (368987/1000000)⟩, ⟨248, true, (340477/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 96, 104, 44, 40, 8], ⟨357, true, (15633/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 31, 51, 109, 104, 28, 80], ⟨169, true, (10503/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 1, 106, 45, 105, 29, 81], ⟨179, true, (3009/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [75, 92, 27, 111, 109, 96, 89], ⟨456, true, (73069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [76, 93, 28, 112, 45, 35, 5], ⟨568, true, (196133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [76, 93, 107, 113, 42, 97, 7], ⟨146, true, (377333/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [75, 88, 52, 111, 117, 103, 32], ⟨267, true, (98683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [76, 89, 53, 112, 114, 98, 36], ⟨378, true, (65791/500000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (65791/500000)⟩, ⟨267, true, (98683/1000000)⟩, ⟨146, true, (377333/1000000)⟩, ⟨568, true, (196133/1000000)⟩, ⟨456, true, (73069/500000)⟩, ⟨179, true, (3009/31250)⟩, ⟨169, true, (10503/100000)⟩, ⟨357, true, (15633/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 28, 105, 109, 47, 48, 114], ⟨56, true, (70543/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [75, 29, 106, 110, 121, 20, 46], ⟨16, true, (20237/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [76, 30, 107, 111, 119, 48, 20], ⟨69, true, (40203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [77, 31, 108, 112, 107, 10, 96], ⟨567, true, (25487/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [77, 101, 38, 113, 19, 103, 14], ⟨468, true, (82471/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 102, 39, 114, 47, 5, 36], ⟨678, true, (1799/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [78, 96, 59, 35, 20, 97, 93], ⟨579, true, (122293/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [77, 95, 60, 111, 112, 11, 9], ⟨467, true, (13727/100000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (13727/100000)⟩, ⟨579, true, (122293/1000000)⟩, ⟨678, true, (1799/12500)⟩, ⟨468, true, (82471/500000)⟩, ⟨567, true, (25487/250000)⟩, ⟨69, true, (40203/250000)⟩, ⟨16, true, (20237/125000)⟩, ⟨56, true, (70543/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [76, 1, 30, 112, 25, 109, 20], ⟨347, true, (193643/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [77, 2, 31, 113, 24, 101, 50], ⟨478, true, (16373/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 100, 60, 1, 21, 101, 97], ⟨579, true, (7917/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [76, 100, 34, 2, 30, 56, 122], ⟨17, true, (80117/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [74, 97, 101, 2, 118, 25, 115], ⟨127, true, (97653/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [75, 98, 102, 3, 15, 38, 19], ⟨167, true, (151267/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [74, 99, 3, 40, 61, 132, 131], ⟨27, true, (16007/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [75, 100, 4, 41, 63, 130, 61], ⟨37, true, (173997/500000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (173997/500000)⟩, ⟨27, true, (16007/100000)⟩, ⟨167, true, (151267/1000000)⟩, ⟨127, true, (97653/500000)⟩, ⟨17, true, (80117/500000)⟩, ⟨579, true, (7917/62500)⟩, ⟨478, true, (16373/100000)⟩, ⟨347, true, (193643/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨37, true, (173997/500000)⟩, ⟨27, true, (16007/100000)⟩, ⟨167, true, (151267/1000000)⟩, ⟨127, true, (97653/500000)⟩, ⟨17, true, (80117/500000)⟩, ⟨579, true, (7917/62500)⟩, ⟨478, true, (16373/100000)⟩, ⟨347, true, (193643/1000000)⟩, ⟨467, true, (13727/100000)⟩, ⟨678, true, (1799/12500)⟩, ⟨468, true, (82471/500000)⟩, ⟨567, true, (25487/250000)⟩, ⟨69, true, (40203/250000)⟩, ⟨16, true, (20237/125000)⟩, ⟨56, true, (70543/200000)⟩, ⟨267, true, (98683/1000000)⟩, ⟨568, true, (196133/1000000)⟩, ⟨179, true, (3009/31250)⟩, ⟨357, true, (15633/100000)⟩, ⟨59, true, (33509/250000)⟩, ⟨128, true, (406203/1000000)⟩, ⟨235, true, (197691/500000)⟩, ⟨34, true, (25173/62500)⟩, ⟨379, true, (67063/500000)⟩, ⟨578, true, (62507/500000)⟩, ⟨256, true, (125727/1000000)⟩, ⟨178, true, (54401/500000)⟩, ⟨139, true, (30989/250000)⟩, ⟨138, true, (54807/250000)⟩, ⟨356, true, (35331/200000)⟩, ⟨35, true, (2849/4000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 24, 29, 32, 37, 39, 42, 46, 47, 51, 53, 54, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [31, 55, 5, 24, 68, 28, 27], ⟨137, true, (98641/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 56, 6, 25, 30, 67, 66], ⟨367, true, (20851/200000)⟩⟩, ⟨.polynomial 52, [32, 51], ⟨58, true, (226027/500000)⟩⟩, ⟨.polynomial 53, [1, 14], ⟨35, true, (713053/1000000)⟩⟩, ⟨.polynomial 54, [5, 86, 78], ⟨25, true, (34607/100000)⟩⟩, ⟨.polynomial 56, [91, 18, 72], ⟨13, true, (43487/125000)⟩⟩, ⟨.polynomial 57, [92, 18, 71], ⟨39, true, (86703/250000)⟩⟩, ⟨.polynomial 58, [90, 11, 67], ⟨14, true, (173117/500000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (173117/500000)⟩, ⟨39, true, (86703/250000)⟩, ⟨13, true, (43487/125000)⟩, ⟨25, true, (34607/100000)⟩, ⟨35, true, (713053/1000000)⟩, ⟨58, true, (226027/500000)⟩, ⟨367, true, (20851/200000)⟩, ⟨137, true, (98641/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [87, 23, 6], ⟨237, true, (147969/500000)⟩⟩, ⟨.polynomial 60, [84, 81, 19], ⟨248, true, (175471/500000)⟩⟩, ⟨.polynomial 78, [84, 13, 68], ⟨125, true, (190653/500000)⟩⟩, ⟨.polynomial 61, [36, 83, 27], ⟨258, true, (20743/50000)⟩⟩, ⟨.polynomial 63, [27, 84, 21], ⟨278, true, (335603/1000000)⟩⟩, ⟨.polynomial 79, [31, 36, 18], ⟨359, true, (52141/125000)⟩⟩, ⟨.polynomial 64, [74, 22, 16], ⟨146, true, (381537/1000000)⟩⟩, ⟨.polynomial 65, [75, 21, 41], ⟨148, true, (91383/250000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (91383/250000)⟩, ⟨146, true, (381537/1000000)⟩, ⟨359, true, (52141/125000)⟩, ⟨278, true, (335603/1000000)⟩, ⟨258, true, (20743/50000)⟩, ⟨125, true, (190653/500000)⟩, ⟨248, true, (175471/500000)⟩, ⟨237, true, (147969/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [22, 75, 71], ⟨489, true, (34973/100000)⟩⟩, ⟨.polynomial 67, [75, 28, 19], ⟨156, true, (69243/200000)⟩⟩, ⟨.polynomial 1, [14, 99, 12, 37, 66], ⟨15, true, (137191/1000000)⟩⟩, ⟨.polynomial 3, [15, 88, 104, 90, 71], ⟨358, true, (122461/1000000)⟩⟩, ⟨.polynomial 7, [16, 87, 106, 88, 70], ⟨356, true, (2762/15625)⟩⟩, ⟨.polynomial 69, [15, 1, 106, 89, 72], ⟨138, true, (110259/500000)⟩⟩, ⟨.polynomial 8, [18, 96, 104, 43, 76], ⟨357, true, (156443/1000000)⟩⟩, ⟨.polynomial 9, [19, 80, 4, 9, 58], ⟨59, true, (1129/8000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (1129/8000)⟩, ⟨357, true, (156443/1000000)⟩, ⟨138, true, (110259/500000)⟩, ⟨356, true, (2762/15625)⟩, ⟨358, true, (122461/1000000)⟩, ⟨15, true, (137191/1000000)⟩, ⟨156, true, (69243/200000)⟩, ⟨489, true, (34973/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 10, [18, 81, 105, 92, 70], ⟨139, true, (125223/1000000)⟩⟩, ⟨.polynomial 13, [101, 111, 10, 116, 100, 19, 77], ⟨126, true, (142507/1000000)⟩⟩, ⟨.polynomial 70, [103, 106, 88, 115, 16, 40, 66], ⟨46, true, (180737/1000000)⟩⟩, ⟨.polynomial 80, [82, 16, 83, 101, 44, 15, 66], ⟨178, true, (55901/500000)⟩⟩, ⟨.polynomial 19, [99, 117, 112, 107, 24, 103, 80], ⟨256, true, (125817/1000000)⟩⟩, ⟨.polynomial 20, [51, 103, 100, 30, 113, 20, 80], ⟨247, true, (79947/500000)⟩⟩, ⟨.polynomial 72, [100, 102, 15, 108, 97, 20, 68], ⟨346, true, (142743/1000000)⟩⟩, ⟨.polynomial 73, [105, 15, 18, 95, 19, 91, 73], ⟨578, true, (65199/500000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (65199/500000)⟩, ⟨346, true, (142743/1000000)⟩, ⟨247, true, (79947/500000)⟩, ⟨256, true, (125817/1000000)⟩, ⟨178, true, (55901/500000)⟩, ⟨46, true, (180737/1000000)⟩, ⟨126, true, (142507/1000000)⟩, ⟨139, true, (125223/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [12, 45, 29, 99, 117, 14, 83], ⟨168, true, (181017/1000000)⟩⟩, ⟨.polynomial 28, [29, 50, 14, 56, 27, 38, 68], ⟨79, true, (149793/1000000)⟩⟩, ⟨.polynomial 29, [30, 89, 14, 0, 119, 39, 79], ⟨379, true, (137397/1000000)⟩⟩, ⟨.polynomial 30, [111, 90, 55, 94, 25, 52, 69], ⟨279, true, (10161/62500)⟩⟩, ⟨.polynomial 32, [122, 9, 5], ⟨34, true, (2603/6250)⟩⟩, ⟨.polynomial 36, [120, 3, 96], ⟨49, true, (335793/1000000)⟩⟩, ⟨.polynomial 37, [117, 113, 7], ⟨234, true, (328743/1000000)⟩⟩, ⟨.polynomial 38, [118, 10, 18], ⟨235, true, (79117/200000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (79117/200000)⟩, ⟨234, true, (328743/1000000)⟩, ⟨49, true, (335793/1000000)⟩, ⟨34, true, (2603/6250)⟩, ⟨279, true, (10161/62500)⟩, ⟨379, true, (137397/1000000)⟩, ⟨79, true, (149793/1000000)⟩, ⟨168, true, (181017/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨235, true, (79117/200000)⟩, ⟨234, true, (328743/1000000)⟩, ⟨49, true, (335793/1000000)⟩, ⟨34, true, (2603/6250)⟩, ⟨279, true, (10161/62500)⟩, ⟨379, true, (137397/1000000)⟩, ⟨79, true, (149793/1000000)⟩, ⟨168, true, (181017/1000000)⟩, ⟨578, true, (65199/500000)⟩, ⟨346, true, (142743/1000000)⟩, ⟨247, true, (79947/500000)⟩, ⟨256, true, (125817/1000000)⟩, ⟨178, true, (55901/500000)⟩, ⟨126, true, (142507/1000000)⟩, ⟨139, true, (125223/1000000)⟩, ⟨59, true, (1129/8000)⟩, ⟨357, true, (156443/1000000)⟩, ⟨138, true, (110259/500000)⟩, ⟨356, true, (2762/15625)⟩, ⟨358, true, (122461/1000000)⟩, ⟨489, true, (34973/100000)⟩, ⟨278, true, (335603/1000000)⟩, ⟨248, true, (175471/500000)⟩, ⟨14, true, (173117/500000)⟩, ⟨39, true, (86703/250000)⟩, ⟨13, true, (43487/125000)⟩, ⟨25, true, (34607/100000)⟩, ⟨35, true, (713053/1000000)⟩, ⟨58, true, (226027/500000)⟩, ⟨137, true, (98641/500000)⟩, ⟨37, true, (173997/500000)⟩, ⟨27, true, (16007/100000)⟩, ⟨17, true, (80117/500000)⟩, ⟨579, true, (7917/62500)⟩, ⟨478, true, (16373/100000)⟩, ⟨347, true, (193643/1000000)⟩, ⟨16, true, (20237/125000)⟩, ⟨56, true, (70543/200000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 27, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 45, 46, 47, 53, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [13, 79, 7], ⟨128, true, (104131/250000)⟩⟩, ⟨.polynomial 75, [36, 6, 67], ⟨349, true, (10601/25000)⟩⟩, ⟨.polynomial 45, [18, 7, 35], ⟨359, true, (13141/31250)⟩⟩, ⟨.polynomial 46, [70, 37, 15], ⟨148, true, (92133/250000)⟩⟩, ⟨.polynomial 76, [69, 12, 16], ⟨158, true, (419/1250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 86, 94, 36, 32, 5], ⟨357, true, (19559/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [66, 85, 93, 102, 12, 10, 68], ⟨679, true, (23563/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 25, 44, 100, 95, 21, 71], ⟨169, true, (105983/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (105983/1000000)⟩, ⟨679, true, (23563/200000)⟩, ⟨357, true, (19559/125000)⟩, ⟨158, true, (419/1250)⟩, ⟨148, true, (92133/250000)⟩, ⟨359, true, (13141/31250)⟩, ⟨349, true, (10601/25000)⟩, ⟨128, true, (104131/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 2, 97, 38, 96, 22, 72], ⟨179, true, (96423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 83, 45, 102, 37, 28, 4], ⟨568, true, (199017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 83, 97, 103, 33, 87, 6], ⟨146, true, (19397/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 78, 43, 101, 107, 93, 24], ⟨267, true, (99117/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 79, 44, 102, 104, 88, 29], ⟨378, true, (131741/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 22, 95, 99, 39, 40, 104], ⟨56, true, (354881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 23, 96, 100, 111, 39, 37], ⟨16, true, (82401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [66, 24, 97, 101, 109, 39, 17], ⟨69, true, (163173/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (163173/1000000)⟩, ⟨16, true, (82401/500000)⟩, ⟨56, true, (354881/1000000)⟩, ⟨378, true, (131741/1000000)⟩, ⟨267, true, (99117/1000000)⟩, ⟨146, true, (19397/50000)⟩, ⟨568, true, (199017/1000000)⟩, ⟨179, true, (96423/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 25, 98, 102, 97, 10, 86], ⟨567, true, (101969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 91, 30, 103, 39, 93, 13], ⟨468, true, (33661/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 92, 31, 104, 39, 5, 30], ⟨678, true, (73853/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [65, 52, 23, 100, 20, 97, 17], ⟨347, true, (196041/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [66, 53, 24, 101, 42, 89, 40], ⟨478, true, (21027/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 88, 50, 1, 18, 89, 85], ⟨579, true, (63889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 88, 27, 2, 47, 45, 110], ⟨17, true, (164231/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [63, 85, 89, 2, 12, 30, 15], ⟨167, true, (154321/1000000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (154321/1000000)⟩, ⟨17, true, (164231/1000000)⟩, ⟨579, true, (63889/500000)⟩, ⟨478, true, (21027/125000)⟩, ⟨347, true, (196041/1000000)⟩, ⟨678, true, (73853/500000)⟩, ⟨468, true, (33661/200000)⟩, ⟨567, true, (101969/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 36, 32, 89, 42, 98, 97], ⟨367, true, (52209/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [63, 87, 3, 33, 51, 120, 119], ⟨27, true, (161431/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [64, 88, 4, 34, 53, 118, 50], ⟨37, true, (35019/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 89, 5, 35, 102, 44, 41], ⟨137, true, (39707/200000)⟩⟩, ⟨.polynomial 52, [55, 84], ⟨58, true, (113141/250000)⟩⟩, ⟨.polynomial 53, [4, 12], ⟨35, true, (713237/1000000)⟩⟩, ⟨.polynomial 54, [4, 119, 111], ⟨25, true, (347431/1000000)⟩⟩, ⟨.polynomial 56, [124, 16, 105], ⟨13, true, (175401/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (175401/500000)⟩, ⟨25, true, (347431/1000000)⟩, ⟨35, true, (713237/1000000)⟩, ⟨58, true, (113141/250000)⟩, ⟨137, true, (39707/200000)⟩, ⟨37, true, (35019/100000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨367, true, (52209/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨13, true, (175401/500000)⟩, ⟨25, true, (347431/1000000)⟩, ⟨35, true, (713237/1000000)⟩, ⟨58, true, (113141/250000)⟩, ⟨137, true, (39707/200000)⟩, ⟨37, true, (35019/100000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨367, true, (52209/500000)⟩, ⟨167, true, (154321/1000000)⟩, ⟨17, true, (164231/1000000)⟩, ⟨579, true, (63889/500000)⟩, ⟨478, true, (21027/125000)⟩, ⟨347, true, (196041/1000000)⟩, ⟨678, true, (73853/500000)⟩, ⟨468, true, (33661/200000)⟩, ⟨567, true, (101969/1000000)⟩, ⟨69, true, (163173/1000000)⟩, ⟨16, true, (82401/500000)⟩, ⟨56, true, (354881/1000000)⟩, ⟨267, true, (99117/1000000)⟩, ⟨146, true, (19397/50000)⟩, ⟨568, true, (199017/1000000)⟩, ⟨179, true, (96423/1000000)⟩, ⟨679, true, (23563/200000)⟩, ⟨357, true, (19559/125000)⟩, ⟨128, true, (104131/250000)⟩, ⟨235, true, (79117/200000)⟩, ⟨34, true, (2603/6250)⟩, ⟨279, true, (10161/62500)⟩, ⟨379, true, (137397/1000000)⟩, ⟨247, true, (79947/500000)⟩, ⟨256, true, (125817/1000000)⟩, ⟨178, true, (55901/500000)⟩, ⟨59, true, (1129/8000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 31, 32, 35, 36, 37, 42, 43, 44, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [89, 16, 68], ⟨39, true, (349173/1000000)⟩⟩, ⟨.polynomial 58, [87, 10, 64], ⟨14, true, (350231/1000000)⟩⟩, ⟨.polynomial 59, [84, 21, 9], ⟨237, true, (59307/200000)⟩⟩, ⟨.polynomial 60, [81, 78, 17], ⟨248, true, (70861/200000)⟩⟩, ⟨.polynomial 61, [35, 79, 25], ⟨258, true, (208917/500000)⟩⟩, ⟨.polynomial 81, [82, 33, 15], ⟨259, true, (191677/500000)⟩⟩, ⟨.polynomial 63, [25, 81, 19], ⟨278, true, (339823/1000000)⟩⟩, ⟨.polynomial 79, [31, 36, 17], ⟨359, true, (421647/1000000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (421647/1000000)⟩, ⟨278, true, (339823/1000000)⟩, ⟨259, true, (191677/500000)⟩, ⟨258, true, (208917/500000)⟩, ⟨248, true, (70861/200000)⟩, ⟨237, true, (59307/200000)⟩, ⟨14, true, (350231/1000000)⟩, ⟨39, true, (349173/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [71, 19, 40], ⟨148, true, (186509/500000)⟩⟩, ⟨.polynomial 66, [20, 71, 67], ⟨489, true, (44277/125000)⟩⟩, ⟨.polynomial 67, [71, 25, 18], ⟨156, true, (34929/100000)⟩⟩, ⟨.polynomial 68, [26, 21, 34], ⟨569, true, (173781/500000)⟩⟩, ⟨.polynomial 1, [14, 96, 12, 45, 63], ⟨15, true, (28141/200000)⟩⟩, ⟨.polynomial 3, [15, 85, 101, 87, 68], ⟨358, true, (61241/500000)⟩⟩, ⟨.polynomial 7, [16, 84, 103, 85, 67], ⟨356, true, (88397/500000)⟩⟩, ⟨.polynomial 69, [15, 1, 103, 86, 69], ⟨138, true, (220933/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (220933/1000000)⟩, ⟨356, true, (88397/500000)⟩, ⟨358, true, (61241/500000)⟩, ⟨15, true, (28141/200000)⟩, ⟨569, true, (173781/500000)⟩, ⟨156, true, (34929/100000)⟩, ⟨489, true, (44277/125000)⟩, ⟨148, true, (186509/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [18, 93, 101, 42, 73], ⟨357, true, (78249/500000)⟩⟩, ⟨.polynomial 9, [19, 77, 4, 9, 55], ⟨59, true, (71773/500000)⟩⟩, ⟨.polynomial 10, [18, 78, 102, 89, 67], ⟨139, true, (125633/1000000)⟩⟩, ⟨.polynomial 13, [98, 108, 39, 113, 97, 19, 74], ⟨126, true, (35889/250000)⟩⟩, ⟨.polynomial 82, [51, 19, 8, 114, 14, 109, 74], ⟨269, true, (31959/250000)⟩⟩, ⟨.polynomial 70, [101, 104, 86, 113, 17, 39, 64], ⟨46, true, (18311/100000)⟩⟩, ⟨.polynomial 71, [80, 101, 81, 52, 44, 18, 66], ⟨178, true, (112753/1000000)⟩⟩, ⟨.polynomial 19, [97, 115, 110, 105, 25, 101, 78], ⟨256, true, (62919/500000)⟩⟩]
def state31 : List Endpoint := [⟨256, true, (62919/500000)⟩, ⟨178, true, (112753/1000000)⟩, ⟨46, true, (18311/100000)⟩, ⟨269, true, (31959/250000)⟩, ⟨126, true, (35889/250000)⟩, ⟨139, true, (125633/1000000)⟩, ⟨59, true, (71773/500000)⟩, ⟨357, true, (78249/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 20, [51, 101, 98, 30, 111, 21, 78], ⟨247, true, (32347/200000)⟩⟩, ⟨.polynomial 72, [98, 100, 45, 106, 95, 21, 66], ⟨346, true, (143843/1000000)⟩⟩, ⟨.polynomial 73, [103, 17, 19, 93, 21, 89, 71], ⟨578, true, (66053/500000)⟩⟩, ⟨.polynomial 25, [13, 44, 30, 97, 115, 16, 81], ⟨168, true, (91231/500000)⟩⟩, ⟨.polynomial 83, [14, 44, 31, 96, 116, 16, 82], ⟨689, true, (181683/1000000)⟩⟩, ⟨.polynomial 28, [31, 51, 16, 58, 29, 39, 67], ⟨79, true, (151851/1000000)⟩⟩, ⟨.polynomial 29, [32, 88, 16, 0, 118, 40, 78], ⟨379, true, (138063/1000000)⟩⟩, ⟨.polynomial 30, [110, 89, 56, 93, 27, 53, 68], ⟨279, true, (4109/25000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (4109/25000)⟩, ⟨379, true, (138063/1000000)⟩, ⟨79, true, (151851/1000000)⟩, ⟨689, true, (181683/1000000)⟩, ⟨168, true, (91231/500000)⟩, ⟨578, true, (66053/500000)⟩, ⟨346, true, (143843/1000000)⟩, ⟨247, true, (32347/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [121, 10, 6], ⟨34, true, (419953/1000000)⟩⟩, ⟨.polynomial 36, [119, 3, 95], ⟨49, true, (337851/1000000)⟩⟩, ⟨.polynomial 37, [116, 112, 8], ⟨234, true, (329843/1000000)⟩⟩, ⟨.polynomial 38, [117, 11, 20], ⟨235, true, (24727/62500)⟩⟩, ⟨.polynomial 44, [16, 111, 8], ⟨128, true, (209509/500000)⟩⟩, ⟨.polynomial 84, [112, 16, 8], ⟨289, true, (402519/1000000)⟩⟩, ⟨.polynomial 75, [50, 7, 100], ⟨349, true, (13347/31250)⟩⟩, ⟨.polynomial 45, [22, 8, 49], ⟨359, true, (422339/1000000)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (422339/1000000)⟩, ⟨349, true, (13347/31250)⟩, ⟨289, true, (402519/1000000)⟩, ⟨128, true, (209509/500000)⟩, ⟨235, true, (24727/62500)⟩, ⟨234, true, (329843/1000000)⟩, ⟨49, true, (337851/1000000)⟩, ⟨34, true, (419953/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨359, true, (422339/1000000)⟩, ⟨349, true, (13347/31250)⟩, ⟨289, true, (402519/1000000)⟩, ⟨128, true, (209509/500000)⟩, ⟨235, true, (24727/62500)⟩, ⟨234, true, (329843/1000000)⟩, ⟨49, true, (337851/1000000)⟩, ⟨34, true, (419953/1000000)⟩, ⟨279, true, (4109/25000)⟩, ⟨379, true, (138063/1000000)⟩, ⟨79, true, (151851/1000000)⟩, ⟨168, true, (91231/500000)⟩, ⟨578, true, (66053/500000)⟩, ⟨346, true, (143843/1000000)⟩, ⟨247, true, (32347/200000)⟩, ⟨256, true, (62919/500000)⟩, ⟨178, true, (112753/1000000)⟩, ⟨126, true, (35889/250000)⟩, ⟨139, true, (125633/1000000)⟩, ⟨59, true, (71773/500000)⟩, ⟨138, true, (220933/1000000)⟩, ⟨356, true, (88397/500000)⟩, ⟨358, true, (61241/500000)⟩, ⟨489, true, (44277/125000)⟩, ⟨278, true, (339823/1000000)⟩, ⟨248, true, (70861/200000)⟩, ⟨14, true, (350231/1000000)⟩, ⟨39, true, (349173/1000000)⟩, ⟨13, true, (175401/500000)⟩, ⟨25, true, (347431/1000000)⟩, ⟨35, true, (713237/1000000)⟩, ⟨58, true, (113141/250000)⟩, ⟨137, true, (39707/200000)⟩, ⟨37, true, (35019/100000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨17, true, (164231/1000000)⟩, ⟨579, true, (63889/500000)⟩, ⟨478, true, (21027/125000)⟩, ⟨16, true, (82401/500000)⟩, ⟨56, true, (354881/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 30, 33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [68, 37, 16], ⟨148, true, (373969/1000000)⟩⟩, ⟨.polynomial 76, [67, 13, 17], ⟨158, true, (337859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 84, 92, 36, 32, 6], ⟨357, true, (19563/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 83, 91, 100, 13, 11, 67], ⟨679, true, (118569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 25, 43, 98, 93, 22, 69], ⟨169, true, (106229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 2, 95, 38, 94, 23, 70], ⟨179, true, (48233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 81, 44, 100, 37, 28, 4], ⟨568, true, (199479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 81, 95, 101, 33, 85, 6], ⟨146, true, (391433/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (391433/1000000)⟩, ⟨568, true, (199479/1000000)⟩, ⟨179, true, (48233/500000)⟩, ⟨169, true, (106229/1000000)⟩, ⟨679, true, (118569/1000000)⟩, ⟨357, true, (19563/125000)⟩, ⟨158, true, (337859/1000000)⟩, ⟨148, true, (373969/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [64, 76, 43, 99, 105, 91, 25], ⟨267, true, (99247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [65, 77, 44, 100, 102, 86, 29], ⟨378, true, (131793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 23, 93, 97, 39, 40, 102], ⟨56, true, (88829/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [64, 24, 94, 98, 109, 39, 37], ⟨16, true, (165777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [65, 25, 95, 99, 107, 39, 18], ⟨69, true, (163797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 26, 96, 100, 95, 10, 84], ⟨567, true, (101973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [66, 89, 31, 101, 39, 91, 13], ⟨468, true, (169547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [67, 90, 32, 102, 39, 5, 31], ⟨678, true, (74477/500000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (74477/500000)⟩, ⟨468, true, (169547/1000000)⟩, ⟨567, true, (101973/1000000)⟩, ⟨69, true, (163797/1000000)⟩, ⟨16, true, (165777/1000000)⟩, ⟨56, true, (88829/250000)⟩, ⟨378, true, (131793/1000000)⟩, ⟨267, true, (99247/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [64, 52, 24, 98, 21, 95, 17], ⟨347, true, (49227/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [65, 53, 25, 99, 42, 87, 40], ⟨478, true, (84861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 86, 50, 1, 18, 87, 83], ⟨579, true, (31993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 86, 28, 2, 47, 45, 108], ⟨17, true, (165437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 84, 87, 2, 12, 31, 15], ⟨167, true, (155169/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 37, 33, 87, 42, 96, 95], ⟨367, true, (104519/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [62, 86, 3, 34, 51, 118, 117], ⟨27, true, (80833/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [63, 87, 4, 35, 53, 116, 50], ⟨37, true, (175417/500000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (175417/500000)⟩, ⟨27, true, (80833/500000)⟩, ⟨367, true, (104519/1000000)⟩, ⟨167, true, (155169/1000000)⟩, ⟨17, true, (165437/1000000)⟩, ⟨579, true, (31993/250000)⟩, ⟨478, true, (84861/500000)⟩, ⟨347, true, (49227/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 88, 5, 36, 100, 44, 42], ⟨137, true, (99459/500000)⟩⟩, ⟨.polynomial 52, [55, 83], ⟨58, true, (452681/1000000)⟩⟩, ⟨.polynomial 53, [4, 12], ⟨35, true, (356671/500000)⟩⟩, ⟨.polynomial 54, [4, 117, 109], ⟨25, true, (173833/500000)⟩⟩, ⟨.polynomial 56, [122, 16, 103], ⟨13, true, (351777/1000000)⟩⟩, ⟨.polynomial 57, [123, 16, 102], ⟨39, true, (349797/1000000)⟩⟩, ⟨.polynomial 58, [121, 10, 98], ⟨14, true, (351437/1000000)⟩⟩, ⟨.polynomial 59, [118, 22, 9], ⟨237, true, (148383/500000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (148383/500000)⟩, ⟨14, true, (351437/1000000)⟩, ⟨39, true, (349797/1000000)⟩, ⟨13, true, (351777/1000000)⟩, ⟨25, true, (173833/500000)⟩, ⟨35, true, (356671/500000)⟩, ⟨58, true, (452681/1000000)⟩, ⟨137, true, (99459/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨237, true, (148383/500000)⟩, ⟨14, true, (351437/1000000)⟩, ⟨39, true, (349797/1000000)⟩, ⟨13, true, (351777/1000000)⟩, ⟨25, true, (173833/500000)⟩, ⟨35, true, (356671/500000)⟩, ⟨58, true, (452681/1000000)⟩, ⟨137, true, (99459/500000)⟩, ⟨37, true, (175417/500000)⟩, ⟨27, true, (80833/500000)⟩, ⟨167, true, (155169/1000000)⟩, ⟨17, true, (165437/1000000)⟩, ⟨579, true, (31993/250000)⟩, ⟨478, true, (84861/500000)⟩, ⟨347, true, (49227/250000)⟩, ⟨678, true, (74477/500000)⟩, ⟨468, true, (169547/1000000)⟩, ⟨567, true, (101973/1000000)⟩, ⟨69, true, (163797/1000000)⟩, ⟨16, true, (165777/1000000)⟩, ⟨56, true, (88829/250000)⟩, ⟨267, true, (99247/1000000)⟩, ⟨146, true, (391433/1000000)⟩, ⟨568, true, (199479/1000000)⟩, ⟨179, true, (48233/500000)⟩, ⟨679, true, (118569/1000000)⟩, ⟨357, true, (19563/125000)⟩, ⟨289, true, (402519/1000000)⟩, ⟨128, true, (209509/500000)⟩, ⟨235, true, (24727/62500)⟩, ⟨34, true, (419953/1000000)⟩, ⟨279, true, (4109/25000)⟩, ⟨379, true, (138063/1000000)⟩, ⟨578, true, (66053/500000)⟩, ⟨247, true, (32347/200000)⟩, ⟨256, true, (62919/500000)⟩, ⟨178, true, (112753/1000000)⟩, ⟨59, true, (71773/500000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 34, 35, 36, 39, 40, 41, 44, 46, 47, 48, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [81, 78, 16], ⟨248, true, (355547/1000000)⟩⟩, ⟨.polynomial 61, [36, 79, 24], ⟨258, true, (418317/1000000)⟩⟩, ⟨.polynomial 81, [82, 33, 14], ⟨259, true, (96333/250000)⟩⟩, ⟨.polynomial 63, [24, 81, 18], ⟨278, true, (341201/1000000)⟩⟩, ⟨.polynomial 79, [30, 36, 16], ⟨359, true, (422539/1000000)⟩⟩, ⟨.polynomial 65, [71, 18, 41], ⟨148, true, (15019/40000)⟩⟩, ⟨.polynomial 66, [19, 71, 68], ⟨489, true, (177861/500000)⟩⟩, ⟨.polynomial 67, [71, 24, 17], ⟨156, true, (175071/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (175071/500000)⟩, ⟨489, true, (177861/500000)⟩, ⟨148, true, (15019/40000)⟩, ⟨359, true, (422539/1000000)⟩, ⟨278, true, (341201/1000000)⟩, ⟨259, true, (96333/250000)⟩, ⟨258, true, (418317/1000000)⟩, ⟨248, true, (355547/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 68, [25, 20, 33], ⟨569, true, (174257/500000)⟩⟩, ⟨.polynomial 85, [42, 21, 71], ⟨589, true, (176539/500000)⟩⟩, ⟨.polynomial 1, [15, 97, 13, 47, 65], ⟨15, true, (141919/1000000)⟩⟩, ⟨.polynomial 3, [16, 86, 102, 88, 70], ⟨358, true, (61247/500000)⟩⟩, ⟨.polynomial 7, [17, 85, 104, 86, 69], ⟨356, true, (176809/1000000)⟩⟩, ⟨.polynomial 69, [16, 1, 104, 87, 71], ⟨138, true, (8843/40000)⟩⟩, ⟨.polynomial 8, [19, 94, 102, 43, 75], ⟨357, true, (156519/1000000)⟩⟩, ⟨.polynomial 9, [20, 78, 4, 10, 57], ⟨59, true, (72143/500000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (72143/500000)⟩, ⟨357, true, (156519/1000000)⟩, ⟨138, true, (8843/40000)⟩, ⟨356, true, (176809/1000000)⟩, ⟨358, true, (61247/500000)⟩, ⟨15, true, (141919/1000000)⟩, ⟨589, true, (176539/500000)⟩, ⟨569, true, (174257/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 10, [19, 79, 103, 90, 69], ⟨139, true, (12577/100000)⟩⟩, ⟨.polynomial 86, [96, 7, 44, 80, 63], ⟨189, true, (46733/500000)⟩⟩, ⟨.polynomial 13, [100, 110, 40, 115, 99, 21, 77], ⟨126, true, (144059/1000000)⟩⟩, ⟨.polynomial 82, [54, 21, 10, 116, 16, 111, 77], ⟨269, true, (64123/500000)⟩⟩, ⟨.polynomial 70, [103, 106, 88, 115, 19, 40, 67], ⟨46, true, (183833/1000000)⟩⟩, ⟨.polynomial 71, [83, 103, 3, 55, 45, 20, 69], ⟨178, true, (28297/250000)⟩⟩, ⟨.polynomial 19, [99, 117, 112, 107, 27, 103, 81], ⟨256, true, (2517/20000)⟩⟩, ⟨.polynomial 20, [53, 103, 100, 32, 113, 23, 81], ⟨247, true, (162211/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (162211/1000000)⟩, ⟨256, true, (2517/20000)⟩, ⟨178, true, (28297/250000)⟩, ⟨46, true, (183833/1000000)⟩, ⟨269, true, (64123/500000)⟩, ⟨126, true, (144059/1000000)⟩, ⟨189, true, (46733/500000)⟩, ⟨139, true, (12577/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 72, [100, 102, 46, 108, 97, 23, 69], ⟨346, true, (18047/125000)⟩⟩, ⟨.polynomial 73, [105, 19, 21, 95, 23, 91, 74], ⟨578, true, (132613/1000000)⟩⟩, ⟨.polynomial 25, [14, 45, 32, 99, 117, 18, 84], ⟨168, true, (45721/250000)⟩⟩, ⟨.polynomial 83, [15, 45, 33, 98, 118, 18, 85], ⟨689, true, (22761/125000)⟩⟩, ⟨.polynomial 28, [33, 52, 17, 60, 31, 40, 70], ⟨79, true, (152417/1000000)⟩⟩, ⟨.polynomial 29, [34, 91, 17, 0, 120, 41, 81], ⟨379, true, (138217/1000000)⟩⟩, ⟨.polynomial 30, [112, 92, 58, 95, 29, 54, 71], ⟨279, true, (41213/250000)⟩⟩, ⟨.polynomial 32, [123, 10, 6], ⟨34, true, (421209/1000000)⟩⟩]
def state41 : List Endpoint := [⟨34, true, (421209/1000000)⟩, ⟨279, true, (41213/250000)⟩, ⟨379, true, (138217/1000000)⟩, ⟨79, true, (152417/1000000)⟩, ⟨689, true, (22761/125000)⟩, ⟨168, true, (45721/250000)⟩, ⟨578, true, (132613/1000000)⟩, ⟨346, true, (18047/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨34, true, (421209/1000000)⟩, ⟨279, true, (41213/250000)⟩, ⟨379, true, (138217/1000000)⟩, ⟨79, true, (152417/1000000)⟩, ⟨689, true, (22761/125000)⟩, ⟨168, true, (45721/250000)⟩, ⟨578, true, (132613/1000000)⟩, ⟨346, true, (18047/125000)⟩, ⟨247, true, (162211/1000000)⟩, ⟨256, true, (2517/20000)⟩, ⟨178, true, (28297/250000)⟩, ⟨269, true, (64123/500000)⟩, ⟨126, true, (144059/1000000)⟩, ⟨139, true, (12577/100000)⟩, ⟨59, true, (72143/500000)⟩, ⟨357, true, (156519/1000000)⟩, ⟨138, true, (8843/40000)⟩, ⟨356, true, (176809/1000000)⟩, ⟨358, true, (61247/500000)⟩, ⟨489, true, (177861/500000)⟩, ⟨278, true, (341201/1000000)⟩, ⟨248, true, (355547/1000000)⟩, ⟨14, true, (351437/1000000)⟩, ⟨39, true, (349797/1000000)⟩, ⟨13, true, (351777/1000000)⟩, ⟨25, true, (173833/500000)⟩, ⟨35, true, (356671/500000)⟩, ⟨58, true, (452681/1000000)⟩, ⟨137, true, (99459/500000)⟩, ⟨37, true, (175417/500000)⟩, ⟨27, true, (80833/500000)⟩, ⟨17, true, (165437/1000000)⟩, ⟨579, true, (31993/250000)⟩, ⟨478, true, (84861/500000)⟩, ⟨347, true, (49227/250000)⟩, ⟨16, true, (165777/1000000)⟩, ⟨56, true, (88829/250000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 25, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 51, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [88, 3, 64], ⟨49, true, (338417/1000000)⟩⟩, ⟨.polynomial 37, [85, 81, 8], ⟨234, true, (41297/125000)⟩⟩, ⟨.polynomial 38, [86, 11, 19], ⟨235, true, (395659/1000000)⟩⟩, ⟨.polynomial 44, [15, 80, 8], ⟨128, true, (419943/1000000)⟩⟩, ⟨.polynomial 84, [81, 15, 8], ⟨289, true, (201667/500000)⟩⟩, ⟨.polynomial 75, [39, 7, 69], ⟨349, true, (137/320)⟩⟩, ⟨.polynomial 45, [21, 8, 38], ⟨359, true, (105677/250000)⟩⟩, ⟨.polynomial 46, [72, 40, 17], ⟨148, true, (37591/100000)⟩⟩]
def state42 : List Endpoint := [⟨148, true, (37591/100000)⟩, ⟨359, true, (105677/250000)⟩, ⟨349, true, (137/320)⟩, ⟨289, true, (201667/500000)⟩, ⟨128, true, (419943/1000000)⟩, ⟨235, true, (395659/1000000)⟩, ⟨234, true, (41297/125000)⟩, ⟨49, true, (338417/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 76, [71, 14, 18], ⟨158, true, (338801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 88, 96, 39, 35, 6], ⟨357, true, (156523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 87, 95, 104, 13, 11, 71], ⟨679, true, (118777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 28, 47, 102, 97, 24, 73], ⟨169, true, (106301/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 2, 99, 41, 98, 25, 74], ⟨179, true, (96481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 85, 48, 104, 40, 31, 4], ⟨568, true, (199637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 85, 99, 105, 36, 89, 6], ⟨146, true, (196273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 80, 46, 103, 109, 95, 27], ⟨267, true, (99309/1000000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (99309/1000000)⟩, ⟨146, true, (196273/500000)⟩, ⟨568, true, (199637/1000000)⟩, ⟨179, true, (96481/1000000)⟩, ⟨169, true, (106301/1000000)⟩, ⟨679, true, (118777/1000000)⟩, ⟨357, true, (156523/1000000)⟩, ⟨158, true, (338801/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 81, 47, 104, 106, 90, 32], ⟨378, true, (13181/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 24, 97, 101, 42, 43, 106], ⟨56, true, (177719/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 25, 98, 102, 113, 42, 40], ⟨16, true, (33217/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [69, 26, 99, 103, 111, 42, 18], ⟨69, true, (81983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 27, 100, 104, 99, 10, 88], ⟨567, true, (12747/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 93, 33, 105, 42, 95, 13], ⟨468, true, (42499/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 94, 34, 106, 42, 5, 32], ⟨678, true, (74723/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [68, 55, 24, 102, 21, 99, 17], ⟨347, true, (197177/1000000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (197177/1000000)⟩, ⟨678, true, (74723/500000)⟩, ⟨468, true, (42499/250000)⟩, ⟨567, true, (12747/125000)⟩, ⟨69, true, (81983/500000)⟩, ⟨16, true, (33217/200000)⟩, ⟨56, true, (177719/500000)⟩, ⟨378, true, (13181/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [69, 56, 25, 103, 45, 91, 43], ⟨478, true, (170187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 90, 53, 1, 18, 91, 87], ⟨579, true, (128011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 90, 28, 2, 50, 48, 112], ⟨17, true, (165799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 88, 91, 2, 12, 32, 15], ⟨167, true, (155429/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 38, 34, 91, 45, 100, 99], ⟨367, true, (20913/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 90, 3, 35, 54, 122, 121], ⟨27, true, (40427/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 91, 4, 36, 56, 120, 53], ⟨37, true, (351019/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 92, 5, 37, 104, 47, 44], ⟨137, true, (199043/1000000)⟩⟩]
def state45 : List Endpoint := [⟨137, true, (199043/1000000)⟩, ⟨37, true, (351019/1000000)⟩, ⟨27, true, (40427/250000)⟩, ⟨367, true, (20913/200000)⟩, ⟨167, true, (155429/1000000)⟩, ⟨17, true, (165799/1000000)⟩, ⟨579, true, (128011/1000000)⟩, ⟨478, true, (170187/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨137, true, (199043/1000000)⟩, ⟨37, true, (351019/1000000)⟩, ⟨27, true, (40427/250000)⟩, ⟨367, true, (20913/200000)⟩, ⟨167, true, (155429/1000000)⟩, ⟨17, true, (165799/1000000)⟩, ⟨579, true, (128011/1000000)⟩, ⟨478, true, (170187/1000000)⟩, ⟨347, true, (197177/1000000)⟩, ⟨678, true, (74723/500000)⟩, ⟨468, true, (42499/250000)⟩, ⟨567, true, (12747/125000)⟩, ⟨69, true, (81983/500000)⟩, ⟨16, true, (33217/200000)⟩, ⟨56, true, (177719/500000)⟩, ⟨267, true, (99309/1000000)⟩, ⟨146, true, (196273/500000)⟩, ⟨568, true, (199637/1000000)⟩, ⟨179, true, (96481/1000000)⟩, ⟨679, true, (118777/1000000)⟩, ⟨357, true, (156523/1000000)⟩, ⟨289, true, (201667/500000)⟩, ⟨128, true, (419943/1000000)⟩, ⟨235, true, (395659/1000000)⟩, ⟨34, true, (421209/1000000)⟩, ⟨279, true, (41213/250000)⟩, ⟨379, true, (138217/1000000)⟩, ⟨578, true, (132613/1000000)⟩, ⟨247, true, (162211/1000000)⟩, ⟨256, true, (2517/20000)⟩, ⟨178, true, (28297/250000)⟩, ⟨59, true, (72143/500000)⟩, ⟨35, true, (356671/500000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 27, 28, 29, 32, 33, 34, 38, 40, 41, 42, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [32, 51], ⟨58, true, (452747/1000000)⟩⟩, ⟨.polynomial 53, [4, 12], ⟨35, true, (713391/1000000)⟩⟩, ⟨.polynomial 54, [4, 85, 77], ⟨25, true, (86927/250000)⟩⟩, ⟨.polynomial 56, [90, 16, 71], ⟨13, true, (70417/200000)⟩⟩, ⟨.polynomial 57, [91, 16, 70], ⟨39, true, (174983/500000)⟩⟩, ⟨.polynomial 58, [89, 10, 66], ⟨14, true, (351799/1000000)⟩⟩, ⟨.polynomial 59, [86, 21, 9], ⟨237, true, (148437/500000)⟩⟩, ⟨.polynomial 60, [83, 80, 17], ⟨248, true, (88999/250000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (88999/250000)⟩, ⟨237, true, (148437/500000)⟩, ⟨14, true, (351799/1000000)⟩, ⟨39, true, (174983/500000)⟩, ⟨13, true, (70417/200000)⟩, ⟨25, true, (86927/250000)⟩, ⟨35, true, (713391/1000000)⟩, ⟨58, true, (452747/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [37, 81, 25], ⟨258, true, (418487/1000000)⟩⟩, ⟨.polynomial 81, [84, 34, 15], ⟨259, true, (385863/1000000)⟩⟩, ⟨.polynomial 63, [25, 83, 19], ⟨278, true, (68351/200000)⟩⟩, ⟨.polynomial 79, [31, 37, 17], ⟨359, true, (422751/1000000)⟩⟩, ⟨.polynomial 65, [73, 19, 42], ⟨148, true, (3011/8000)⟩⟩, ⟨.polynomial 66, [20, 73, 70], ⟨489, true, (356187/1000000)⟩⟩, ⟨.polynomial 67, [73, 25, 18], ⟨156, true, (70081/200000)⟩⟩, ⟨.polynomial 68, [26, 21, 34], ⟨569, true, (87191/250000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (87191/250000)⟩, ⟨156, true, (70081/200000)⟩, ⟨489, true, (356187/1000000)⟩, ⟨148, true, (3011/8000)⟩, ⟨359, true, (422751/1000000)⟩, ⟨278, true, (68351/200000)⟩, ⟨259, true, (385863/1000000)⟩, ⟨258, true, (418487/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 85, [43, 22, 73], ⟨589, true, (44203/125000)⟩⟩, ⟨.polynomial 1, [15, 99, 13, 48, 67], ⟨15, true, (28459/200000)⟩⟩, ⟨.polynomial 3, [16, 88, 104, 90, 72], ⟨358, true, (122499/1000000)⟩⟩, ⟨.polynomial 7, [17, 87, 106, 88, 71], ⟨356, true, (11051/62500)⟩⟩, ⟨.polynomial 69, [16, 1, 106, 89, 73], ⟨138, true, (691/3125)⟩⟩, ⟨.polynomial 8, [19, 96, 104, 44, 77], ⟨357, true, (15653/100000)⟩⟩, ⟨.polynomial 9, [20, 80, 4, 10, 59], ⟨59, true, (144507/1000000)⟩⟩, ⟨.polynomial 10, [19, 81, 105, 92, 71], ⟨139, true, (62907/500000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (62907/500000)⟩, ⟨59, true, (144507/1000000)⟩, ⟨357, true, (15653/100000)⟩, ⟨138, true, (691/3125)⟩, ⟨356, true, (11051/62500)⟩, ⟨358, true, (122499/1000000)⟩, ⟨15, true, (28459/200000)⟩, ⟨589, true, (44203/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 86, [98, 7, 45, 82, 65], ⟨189, true, (46817/500000)⟩⟩, ⟨.polynomial 13, [102, 112, 41, 117, 101, 21, 79], ⟨126, true, (144219/1000000)⟩⟩, ⟨.polynomial 82, [55, 21, 10, 118, 16, 113, 79], ⟨269, true, (64179/500000)⟩⟩, ⟨.polynomial 70, [105, 108, 90, 117, 19, 41, 69], ⟨46, true, (2301/12500)⟩⟩, ⟨.polynomial 71, [85, 105, 3, 56, 46, 20, 71], ⟨178, true, (56663/500000)⟩⟩, ⟨.polynomial 19, [101, 119, 114, 109, 27, 105, 83], ⟨256, true, (25171/200000)⟩⟩, ⟨.polynomial 20, [54, 105, 102, 32, 115, 23, 83], ⟨247, true, (32477/200000)⟩⟩, ⟨.polynomial 72, [102, 104, 47, 110, 99, 23, 71], ⟨346, true, (18069/125000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (18069/125000)⟩, ⟨247, true, (32477/200000)⟩, ⟨256, true, (25171/200000)⟩, ⟨178, true, (56663/500000)⟩, ⟨46, true, (2301/12500)⟩, ⟨269, true, (64179/500000)⟩, ⟨126, true, (144219/1000000)⟩, ⟨189, true, (46817/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 73, [107, 19, 21, 97, 23, 93, 76], ⟨578, true, (66403/500000)⟩⟩, ⟨.polynomial 25, [14, 46, 32, 101, 119, 18, 86], ⟨168, true, (183019/1000000)⟩⟩, ⟨.polynomial 83, [15, 46, 33, 100, 120, 18, 87], ⟨689, true, (911/5000)⟩⟩, ⟨.polynomial 28, [33, 53, 17, 61, 31, 41, 72], ⟨79, true, (152579/1000000)⟩⟩, ⟨.polynomial 29, [34, 93, 17, 0, 122, 42, 83], ⟨379, true, (69129/500000)⟩⟩, ⟨.polynomial 30, [114, 94, 59, 97, 29, 55, 73], ⟨279, true, (20629/125000)⟩⟩, ⟨.polynomial 32, [125, 10, 6], ⟨34, true, (6588/15625)⟩⟩, ⟨.polynomial 36, [123, 3, 99], ⟨49, true, (338579/1000000)⟩⟩]
def state50 : List Endpoint := [⟨49, true, (338579/1000000)⟩, ⟨34, true, (6588/15625)⟩, ⟨279, true, (20629/125000)⟩, ⟨379, true, (69129/500000)⟩, ⟨79, true, (152579/1000000)⟩, ⟨689, true, (911/5000)⟩, ⟨168, true, (183019/1000000)⟩, ⟨578, true, (66403/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨49, true, (338579/1000000)⟩, ⟨34, true, (6588/15625)⟩, ⟨279, true, (20629/125000)⟩, ⟨379, true, (69129/500000)⟩, ⟨79, true, (152579/1000000)⟩, ⟨689, true, (911/5000)⟩, ⟨168, true, (183019/1000000)⟩, ⟨578, true, (66403/500000)⟩, ⟨346, true, (18069/125000)⟩, ⟨247, true, (32477/200000)⟩, ⟨256, true, (25171/200000)⟩, ⟨178, true, (56663/500000)⟩, ⟨269, true, (64179/500000)⟩, ⟨126, true, (144219/1000000)⟩, ⟨139, true, (62907/500000)⟩, ⟨59, true, (144507/1000000)⟩, ⟨357, true, (15653/100000)⟩, ⟨138, true, (691/3125)⟩, ⟨356, true, (11051/62500)⟩, ⟨358, true, (122499/1000000)⟩, ⟨489, true, (356187/1000000)⟩, ⟨278, true, (68351/200000)⟩, ⟨248, true, (88999/250000)⟩, ⟨14, true, (351799/1000000)⟩, ⟨39, true, (174983/500000)⟩, ⟨13, true, (70417/200000)⟩, ⟨25, true, (86927/250000)⟩, ⟨35, true, (713391/1000000)⟩, ⟨58, true, (452747/1000000)⟩, ⟨137, true, (199043/1000000)⟩, ⟨37, true, (351019/1000000)⟩, ⟨27, true, (40427/250000)⟩, ⟨17, true, (165799/1000000)⟩, ⟨579, true, (128011/1000000)⟩, ⟨478, true, (170187/1000000)⟩, ⟨347, true, (197177/1000000)⟩, ⟨16, true, (33217/200000)⟩, ⟨56, true, (177719/500000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 26, 29, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 53, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [85, 81, 8], ⟨234, true, (41319/125000)⟩⟩, ⟨.polynomial 38, [86, 11, 19], ⟨235, true, (395671/1000000)⟩⟩, ⟨.polynomial 44, [15, 80, 8], ⟨128, true, (210119/500000)⟩⟩, ⟨.polynomial 84, [81, 15, 8], ⟨289, true, (201779/500000)⟩⟩, ⟨.polynomial 75, [39, 7, 69], ⟨349, true, (85687/200000)⟩⟩, ⟨.polynomial 45, [21, 8, 38], ⟨359, true, (422799/1000000)⟩⟩, ⟨.polynomial 46, [72, 40, 17], ⟨148, true, (376513/1000000)⟩⟩, ⟨.polynomial 76, [71, 14, 18], ⟨158, true, (84783/250000)⟩⟩]
def state51 : List Endpoint := [⟨158, true, (84783/250000)⟩, ⟨148, true, (376513/1000000)⟩, ⟨359, true, (422799/1000000)⟩, ⟨349, true, (85687/200000)⟩, ⟨289, true, (201779/500000)⟩, ⟨128, true, (210119/500000)⟩, ⟨235, true, (395671/1000000)⟩, ⟨234, true, (41319/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 88, 96, 39, 35, 6], ⟨357, true, (39133/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 87, 95, 104, 13, 11, 71], ⟨679, true, (29711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 28, 47, 102, 97, 24, 73], ⟨169, true, (106323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 2, 99, 41, 98, 25, 74], ⟨179, true, (48243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 85, 48, 104, 40, 31, 4], ⟨568, true, (199697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 85, 99, 105, 36, 89, 6], ⟨146, true, (98221/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 80, 46, 103, 109, 95, 27], ⟨267, true, (99329/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 81, 47, 104, 106, 90, 32], ⟨378, true, (16477/125000)⟩⟩]
def state52 : List Endpoint := [⟨378, true, (16477/125000)⟩, ⟨267, true, (99329/1000000)⟩, ⟨146, true, (98221/250000)⟩, ⟨568, true, (199697/1000000)⟩, ⟨179, true, (48243/500000)⟩, ⟨169, true, (106323/1000000)⟩, ⟨679, true, (29711/250000)⟩, ⟨357, true, (39133/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 24, 97, 101, 42, 43, 106], ⟨56, true, (355473/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [68, 25, 98, 102, 113, 42, 40], ⟨16, true, (8309/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [69, 26, 99, 103, 111, 42, 18], ⟨69, true, (41003/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 27, 100, 104, 99, 10, 88], ⟨567, true, (101977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [70, 93, 33, 105, 42, 95, 13], ⟨468, true, (34029/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 94, 34, 106, 42, 5, 32], ⟨678, true, (74809/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [68, 55, 24, 102, 21, 99, 17], ⟨347, true, (24657/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [69, 56, 25, 103, 45, 91, 43], ⟨478, true, (34067/200000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (34067/200000)⟩, ⟨347, true, (24657/125000)⟩, ⟨678, true, (74809/500000)⟩, ⟨468, true, (34029/200000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨69, true, (41003/250000)⟩, ⟨16, true, (8309/50000)⟩, ⟨56, true, (355473/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 90, 53, 1, 18, 91, 87], ⟨579, true, (128021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 90, 28, 2, 50, 48, 112], ⟨17, true, (41477/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 88, 91, 2, 12, 32, 15], ⟨167, true, (155509/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 38, 34, 91, 45, 100, 99], ⟨367, true, (5229/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 90, 3, 35, 54, 122, 121], ⟨27, true, (161717/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 91, 4, 36, 56, 120, 53], ⟨37, true, (175539/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 92, 5, 37, 104, 47, 44], ⟨137, true, (99541/500000)⟩⟩, ⟨.polynomial 52, [58, 87], ⟨58, true, (452779/1000000)⟩⟩]
def state54 : List Endpoint := [⟨58, true, (452779/1000000)⟩, ⟨137, true, (99541/500000)⟩, ⟨37, true, (175539/500000)⟩, ⟨27, true, (161717/1000000)⟩, ⟨367, true, (5229/50000)⟩, ⟨167, true, (155509/1000000)⟩, ⟨17, true, (41477/250000)⟩, ⟨579, true, (128021/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨58, true, (452779/1000000)⟩, ⟨137, true, (99541/500000)⟩, ⟨37, true, (175539/500000)⟩, ⟨27, true, (161717/1000000)⟩, ⟨367, true, (5229/50000)⟩, ⟨167, true, (155509/1000000)⟩, ⟨17, true, (41477/250000)⟩, ⟨579, true, (128021/1000000)⟩, ⟨478, true, (34067/200000)⟩, ⟨347, true, (24657/125000)⟩, ⟨678, true, (74809/500000)⟩, ⟨468, true, (34029/200000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨69, true, (41003/250000)⟩, ⟨16, true, (8309/50000)⟩, ⟨56, true, (355473/1000000)⟩, ⟨267, true, (99329/1000000)⟩, ⟨146, true, (98221/250000)⟩, ⟨568, true, (199697/1000000)⟩, ⟨179, true, (48243/500000)⟩, ⟨679, true, (29711/250000)⟩, ⟨357, true, (39133/250000)⟩, ⟨289, true, (201779/500000)⟩, ⟨128, true, (210119/500000)⟩, ⟨235, true, (395671/1000000)⟩, ⟨34, true, (6588/15625)⟩, ⟨279, true, (20629/125000)⟩, ⟨379, true, (69129/500000)⟩, ⟨578, true, (66403/500000)⟩, ⟨247, true, (32477/200000)⟩, ⟨256, true, (25171/200000)⟩, ⟨178, true, (56663/500000)⟩, ⟨59, true, (144507/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨258, false, (2058109421/2500000000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨245, true, (87954390387/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 28, 29, 30, 33, 34, 35, 39, 41, 42, 43, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [4, 12], ⟨35, true, (713407/1000000)⟩⟩, ⟨.polynomial 54, [4, 84, 76], ⟨25, true, (347717/1000000)⟩⟩, ⟨.polynomial 56, [89, 16, 70], ⟨13, true, (17609/50000)⟩⟩, ⟨.polynomial 57, [90, 16, 69], ⟨39, true, (87503/250000)⟩⟩, ⟨.polynomial 58, [88, 10, 65], ⟨14, true, (87977/250000)⟩⟩, ⟨.polynomial 59, [85, 21, 9], ⟨237, true, (296909/1000000)⟩⟩, ⟨.polynomial 60, [82, 79, 17], ⟨248, true, (71229/200000)⟩⟩, ⟨.polynomial 61, [37, 80, 25], ⟨258, true, (52319/125000)⟩⟩]
def state55 : List Endpoint := [⟨258, true, (52319/125000)⟩, ⟨248, true, (71229/200000)⟩, ⟨237, true, (296909/1000000)⟩, ⟨14, true, (87977/250000)⟩, ⟨39, true, (87503/250000)⟩, ⟨13, true, (17609/50000)⟩, ⟨25, true, (347717/1000000)⟩, ⟨35, true, (713407/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [83, 34, 15], ⟨259, true, (386053/1000000)⟩⟩, ⟨.polynomial 63, [25, 82, 19], ⟨278, true, (341947/1000000)⟩⟩, ⟨.polynomial 79, [31, 37, 17], ⟨359, true, (422811/1000000)⟩⟩, ⟨.polynomial 65, [72, 19, 42], ⟨148, true, (376661/1000000)⟩⟩, ⟨.polynomial 66, [20, 72, 69], ⟨489, true, (71267/200000)⟩⟩, ⟨.polynomial 67, [72, 25, 18], ⟨156, true, (175243/500000)⟩⟩, ⟨.polynomial 68, [26, 21, 34], ⟨569, true, (174421/500000)⟩⟩, ⟨.polynomial 85, [43, 22, 72], ⟨589, true, (353827/1000000)⟩⟩]
def state56 : List Endpoint := [⟨589, true, (353827/1000000)⟩, ⟨569, true, (174421/500000)⟩, ⟨156, true, (175243/500000)⟩, ⟨489, true, (71267/200000)⟩, ⟨148, true, (376661/1000000)⟩, ⟨359, true, (422811/1000000)⟩, ⟨278, true, (341947/1000000)⟩, ⟨259, true, (386053/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 1, [15, 98, 13, 48, 66], ⟨15, true, (17801/125000)⟩⟩, ⟨.polynomial 3, [16, 87, 103, 89, 71], ⟨358, true, (122501/1000000)⟩⟩, ⟨.polynomial 7, [17, 86, 105, 87, 70], ⟨356, true, (88409/500000)⟩⟩, ⟨.polynomial 69, [16, 1, 105, 88, 72], ⟨138, true, (110567/500000)⟩⟩, ⟨.polynomial 8, [19, 95, 103, 44, 76], ⟨357, true, (78267/500000)⟩⟩, ⟨.polynomial 9, [20, 79, 4, 10, 58], ⟨59, true, (144573/1000000)⟩⟩, ⟨.polynomial 10, [19, 80, 104, 91, 70], ⟨139, true, (125827/1000000)⟩⟩, ⟨.polynomial 86, [97, 7, 45, 81, 64], ⟨189, true, (93687/1000000)⟩⟩]
def state57 : List Endpoint := [⟨189, true, (93687/1000000)⟩, ⟨139, true, (125827/1000000)⟩, ⟨59, true, (144573/1000000)⟩, ⟨357, true, (78267/500000)⟩, ⟨138, true, (110567/500000)⟩, ⟨356, true, (88409/500000)⟩, ⟨358, true, (122501/1000000)⟩, ⟨15, true, (17801/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 13, [101, 111, 41, 116, 100, 21, 78], ⟨126, true, (36067/250000)⟩⟩, ⟨.polynomial 82, [55, 21, 10, 117, 16, 112, 78], ⟨269, true, (25679/200000)⟩⟩, ⟨.polynomial 70, [104, 107, 89, 116, 19, 41, 68], ⟨46, true, (184159/1000000)⟩⟩, ⟨.polynomial 71, [84, 104, 3, 56, 46, 20, 70], ⟨178, true, (113373/1000000)⟩⟩, ⟨.polynomial 19, [100, 118, 113, 108, 27, 104, 82], ⟨256, true, (125857/1000000)⟩⟩, ⟨.polynomial 20, [54, 104, 101, 32, 114, 23, 82], ⟨247, true, (81221/500000)⟩⟩, ⟨.polynomial 72, [101, 103, 47, 109, 98, 23, 70], ⟨346, true, (144607/1000000)⟩⟩, ⟨.polynomial 73, [106, 19, 21, 96, 23, 92, 75], ⟨578, true, (13287/100000)⟩⟩]
def state58 : List Endpoint := [⟨578, true, (13287/100000)⟩, ⟨346, true, (144607/1000000)⟩, ⟨247, true, (81221/500000)⟩, ⟨256, true, (125857/1000000)⟩, ⟨178, true, (113373/1000000)⟩, ⟨46, true, (184159/1000000)⟩, ⟨269, true, (25679/200000)⟩, ⟨126, true, (36067/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 25, [14, 46, 32, 100, 118, 18, 85], ⟨168, true, (91531/500000)⟩⟩, ⟨.polynomial 83, [15, 46, 33, 99, 119, 18, 86], ⟨689, true, (36447/200000)⟩⟩, ⟨.polynomial 28, [33, 53, 17, 61, 31, 41, 71], ⟨79, true, (38157/250000)⟩⟩, ⟨.polynomial 29, [34, 92, 17, 0, 121, 42, 82], ⟨379, true, (138271/1000000)⟩⟩, ⟨.polynomial 30, [113, 93, 59, 96, 29, 55, 72], ⟨279, true, (16509/100000)⟩⟩, ⟨.polynomial 32, [124, 10, 6], ⟨34, true, (210883/500000)⟩⟩, ⟨.polynomial 36, [122, 3, 98], ⟨49, true, (84657/250000)⟩⟩, ⟨.polynomial 37, [119, 115, 8], ⟨234, true, (330607/1000000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (330607/1000000)⟩, ⟨49, true, (84657/250000)⟩, ⟨34, true, (210883/500000)⟩, ⟨279, true, (16509/100000)⟩, ⟨379, true, (138271/1000000)⟩, ⟨79, true, (38157/250000)⟩, ⟨689, true, (36447/200000)⟩, ⟨168, true, (91531/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨234, true, (330607/1000000)⟩, ⟨49, true, (84657/250000)⟩, ⟨34, true, (210883/500000)⟩, ⟨279, true, (16509/100000)⟩, ⟨379, true, (138271/1000000)⟩, ⟨79, true, (38157/250000)⟩, ⟨689, true, (36447/200000)⟩, ⟨168, true, (91531/500000)⟩, ⟨578, true, (13287/100000)⟩, ⟨346, true, (144607/1000000)⟩, ⟨247, true, (81221/500000)⟩, ⟨256, true, (125857/1000000)⟩, ⟨178, true, (113373/1000000)⟩, ⟨269, true, (25679/200000)⟩, ⟨126, true, (36067/250000)⟩, ⟨139, true, (125827/1000000)⟩, ⟨59, true, (144573/1000000)⟩, ⟨357, true, (78267/500000)⟩, ⟨138, true, (110567/500000)⟩, ⟨356, true, (88409/500000)⟩, ⟨358, true, (122501/1000000)⟩, ⟨489, true, (71267/200000)⟩, ⟨278, true, (341947/1000000)⟩, ⟨248, true, (71229/200000)⟩, ⟨14, true, (87977/250000)⟩, ⟨39, true, (87503/250000)⟩, ⟨13, true, (17609/50000)⟩, ⟨25, true, (347717/1000000)⟩, ⟨35, true, (713407/1000000)⟩, ⟨58, true, (452779/1000000)⟩, ⟨137, true, (99541/500000)⟩, ⟨37, true, (175539/500000)⟩, ⟨17, true, (41477/250000)⟩, ⟨579, true, (128021/1000000)⟩, ⟨478, true, (34067/200000)⟩, ⟨347, true, (24657/125000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨16, true, (8309/50000)⟩, ⟨56, true, (355473/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨28, false, (118398123829/250000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 27, 30, 33, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 52, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 38, [84, 11, 19], ⟨235, true, (15827/40000)⟩⟩, ⟨.polynomial 44, [15, 79, 8], ⟨128, true, (42033/100000)⟩⟩, ⟨.polynomial 84, [80, 15, 8], ⟨289, true, (40363/100000)⟩⟩, ⟨.polynomial 75, [38, 7, 68], ⟨349, true, (428527/1000000)⟩⟩, ⟨.polynomial 45, [21, 8, 37], ⟨359, true, (211413/500000)⟩⟩, ⟨.polynomial 46, [71, 39, 17], ⟨148, true, (94177/250000)⟩⟩, ⟨.polynomial 76, [70, 14, 18], ⟨158, true, (339243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 85, 92, 101, 12, 10, 69], ⟨679, true, (23773/200000)⟩⟩]
def state60 : List Endpoint := [⟨679, true, (23773/200000)⟩, ⟨158, true, (339243/1000000)⟩, ⟨148, true, (94177/250000)⟩, ⟨359, true, (211413/500000)⟩, ⟨349, true, (428527/1000000)⟩, ⟨289, true, (40363/100000)⟩, ⟨128, true, (42033/100000)⟩, ⟨235, true, (15827/40000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 27, 46, 99, 94, 23, 71], ⟨169, true, (10633/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 26, 96, 40, 95, 24, 72], ⟨179, true, (96487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 83, 47, 101, 39, 30, 3], ⟨568, true, (99859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 83, 96, 102, 35, 87, 5], ⟨146, true, (98247/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 78, 44, 100, 106, 93, 26], ⟨267, true, (19867/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [67, 79, 45, 101, 103, 88, 31], ⟨378, true, (131817/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 23, 95, 98, 41, 42, 103], ⟨56, true, (355483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 24, 96, 99, 110, 41, 39], ⟨16, true, (166209/1000000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (166209/1000000)⟩, ⟨56, true, (355483/1000000)⟩, ⟨378, true, (131817/1000000)⟩, ⟨267, true, (19867/200000)⟩, ⟨146, true, (98247/250000)⟩, ⟨568, true, (99859/500000)⟩, ⟨179, true, (96487/1000000)⟩, ⟨169, true, (10633/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [67, 25, 97, 100, 108, 41, 17], ⟨69, true, (82013/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [67, 90, 31, 101, 40, 92, 11], ⟨468, true, (170193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 91, 32, 102, 40, 4, 30], ⟨678, true, (149677/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [66, 52, 22, 99, 19, 96, 15], ⟨347, true, (1233/6250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [67, 53, 23, 100, 43, 88, 41], ⟨478, true, (85191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 87, 51, 1, 16, 88, 84], ⟨579, true, (16003/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 87, 26, 2, 48, 46, 108], ⟨17, true, (165941/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [64, 85, 88, 2, 11, 30, 14], ⟨167, true, (77767/500000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (77767/500000)⟩, ⟨17, true, (165941/1000000)⟩, ⟨579, true, (16003/125000)⟩, ⟨478, true, (85191/500000)⟩, ⟨347, true, (1233/6250)⟩, ⟨678, true, (149677/1000000)⟩, ⟨468, true, (170193/1000000)⟩, ⟨69, true, (82013/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 36, 32, 88, 43, 97, 96], ⟨367, true, (20917/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [64, 87, 3, 33, 52, 118, 117], ⟨27, true, (161719/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 88, 4, 34, 100, 44, 41], ⟨137, true, (99547/500000)⟩⟩, ⟨.polynomial 52, [55, 83], ⟨58, true, (452789/1000000)⟩⟩, ⟨.polynomial 53, [3, 64], ⟨35, true, (178353/250000)⟩⟩, ⟨.polynomial 56, [120, 13, 102], ⟨13, true, (352209/1000000)⟩⟩, ⟨.polynomial 57, [121, 13, 101], ⟨39, true, (175013/500000)⟩⟩, ⟨.polynomial 58, [119, 8, 97], ⟨14, true, (351941/1000000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (351941/1000000)⟩, ⟨39, true, (175013/500000)⟩, ⟨13, true, (352209/1000000)⟩, ⟨35, true, (178353/250000)⟩, ⟨58, true, (452789/1000000)⟩, ⟨137, true, (99547/500000)⟩, ⟨27, true, (161719/1000000)⟩, ⟨367, true, (20917/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨14, true, (351941/1000000)⟩, ⟨39, true, (175013/500000)⟩, ⟨13, true, (352209/1000000)⟩, ⟨35, true, (178353/250000)⟩, ⟨58, true, (452789/1000000)⟩, ⟨137, true, (99547/500000)⟩, ⟨27, true, (161719/1000000)⟩, ⟨367, true, (20917/200000)⟩, ⟨167, true, (77767/500000)⟩, ⟨17, true, (165941/1000000)⟩, ⟨579, true, (16003/125000)⟩, ⟨478, true, (85191/500000)⟩, ⟨347, true, (1233/6250)⟩, ⟨678, true, (149677/1000000)⟩, ⟨468, true, (170193/1000000)⟩, ⟨69, true, (82013/500000)⟩, ⟨16, true, (166209/1000000)⟩, ⟨56, true, (355483/1000000)⟩, ⟨267, true, (19867/200000)⟩, ⟨146, true, (98247/250000)⟩, ⟨568, true, (99859/500000)⟩, ⟨179, true, (96487/1000000)⟩, ⟨679, true, (23773/200000)⟩, ⟨289, true, (40363/100000)⟩, ⟨128, true, (42033/100000)⟩, ⟨235, true, (15827/40000)⟩, ⟨34, true, (210883/500000)⟩, ⟨279, true, (16509/100000)⟩, ⟨379, true, (138271/1000000)⟩, ⟨578, true, (13287/100000)⟩, ⟨247, true, (81221/500000)⟩, ⟨256, true, (125857/1000000)⟩, ⟨178, true, (113373/1000000)⟩, ⟨59, true, (144573/1000000)⟩, ⟨357, true, (78267/500000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 29, 30, 31, 34, 35, 36, 40, 42, 43, 44, 48, 49, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [80, 18, 7], ⟨237, true, (7423/25000)⟩⟩, ⟨.polynomial 60, [78, 75, 15], ⟨248, true, (356193/1000000)⟩⟩, ⟨.polynomial 61, [33, 76, 22], ⟨258, true, (16743/40000)⟩⟩, ⟨.polynomial 81, [79, 30, 13], ⟨259, true, (193057/500000)⟩⟩, ⟨.polynomial 63, [22, 78, 17], ⟨278, true, (85503/250000)⟩⟩, ⟨.polynomial 79, [39, 33, 15], ⟨359, true, (422829/1000000)⟩⟩, ⟨.polynomial 65, [68, 17, 38], ⟨148, true, (75351/200000)⟩⟩, ⟨.polynomial 66, [18, 68, 65], ⟨489, true, (178191/500000)⟩⟩]
def state64 : List Endpoint := [⟨489, true, (178191/500000)⟩, ⟨148, true, (75351/200000)⟩, ⟨359, true, (422829/1000000)⟩, ⟨278, true, (85503/250000)⟩, ⟨259, true, (193057/500000)⟩, ⟨258, true, (16743/40000)⟩, ⟨248, true, (356193/1000000)⟩, ⟨237, true, (7423/25000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [68, 43, 16], ⟨156, true, (350511/1000000)⟩⟩, ⟨.polynomial 68, [44, 19, 31], ⟨569, true, (174433/500000)⟩⟩, ⟨.polynomial 85, [39, 20, 68], ⟨589, true, (176947/500000)⟩⟩, ⟨.polynomial 1, [14, 93, 13, 44, 63], ⟨15, true, (71221/500000)⟩⟩, ⟨.polynomial 3, [15, 83, 98, 85, 68], ⟨358, true, (61251/500000)⟩⟩, ⟨.polynomial 7, [16, 82, 100, 83, 67], ⟨356, true, (176819/1000000)⟩⟩, ⟨.polynomial 69, [16, 1, 100, 84, 69], ⟨138, true, (110569/500000)⟩⟩, ⟨.polynomial 8, [18, 91, 98, 40, 72], ⟨357, true, (31307/200000)⟩⟩]
def state65 : List Endpoint := [⟨357, true, (31307/200000)⟩, ⟨138, true, (110569/500000)⟩, ⟨356, true, (176819/1000000)⟩, ⟨358, true, (61251/500000)⟩, ⟨15, true, (71221/500000)⟩, ⟨589, true, (176947/500000)⟩, ⟨569, true, (174433/500000)⟩, ⟨156, true, (350511/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [19, 75, 4, 10, 56], ⟨59, true, (144593/1000000)⟩⟩, ⟨.polynomial 10, [19, 76, 99, 87, 67], ⟨139, true, (125831/1000000)⟩⟩, ⟨.polynomial 86, [93, 7, 41, 77, 62], ⟨189, true, (11713/125000)⟩⟩, ⟨.polynomial 13, [97, 106, 38, 110, 96, 21, 75], ⟨126, true, (144283/1000000)⟩⟩, ⟨.polynomial 82, [51, 21, 10, 111, 16, 107, 75], ⟨269, true, (128407/1000000)⟩⟩, ⟨.polynomial 71, [79, 99, 2, 51, 42, 19, 66], ⟨178, true, (28347/250000)⟩⟩, ⟨.polynomial 20, [48, 98, 95, 28, 107, 21, 77], ⟨247, true, (8123/50000)⟩⟩, ⟨.polynomial 72, [95, 97, 42, 102, 92, 21, 66], ⟨346, true, (9039/62500)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (9039/62500)⟩, ⟨247, true, (8123/50000)⟩, ⟨178, true, (28347/250000)⟩, ⟨269, true, (128407/1000000)⟩, ⟨126, true, (144283/1000000)⟩, ⟨189, true, (11713/125000)⟩, ⟨139, true, (125831/1000000)⟩, ⟨59, true, (144593/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 73, [100, 17, 19, 90, 21, 86, 70], ⟨578, true, (33223/250000)⟩⟩, ⟨.polynomial 25, [12, 41, 29, 94, 111, 16, 80], ⟨168, true, (7323/40000)⟩⟩, ⟨.polynomial 83, [13, 41, 30, 93, 112, 16, 81], ⟨689, true, (36449/200000)⟩⟩, ⟨.polynomial 28, [30, 48, 15, 55, 29, 37, 67], ⟨79, true, (76321/500000)⟩⟩, ⟨.polynomial 29, [31, 86, 15, 0, 114, 38, 77], ⟨379, true, (69137/500000)⟩⟩, ⟨.polynomial 30, [107, 87, 53, 90, 27, 50, 68], ⟨279, true, (165109/1000000)⟩⟩, ⟨.polynomial 36, [114, 2, 91], ⟨49, true, (169321/500000)⟩⟩, ⟨.polynomial 37, [111, 108, 7], ⟨234, true, (5166/15625)⟩⟩]
def state67 : List Endpoint := [⟨234, true, (5166/15625)⟩, ⟨49, true, (169321/500000)⟩, ⟨279, true, (165109/1000000)⟩, ⟨379, true, (69137/500000)⟩, ⟨79, true, (76321/500000)⟩, ⟨689, true, (36449/200000)⟩, ⟨168, true, (7323/40000)⟩, ⟨578, true, (33223/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨234, true, (5166/15625)⟩, ⟨49, true, (169321/500000)⟩, ⟨279, true, (165109/1000000)⟩, ⟨379, true, (69137/500000)⟩, ⟨689, true, (36449/200000)⟩, ⟨168, true, (7323/40000)⟩, ⟨578, true, (33223/250000)⟩, ⟨346, true, (9039/62500)⟩, ⟨247, true, (8123/50000)⟩, ⟨178, true, (28347/250000)⟩, ⟨269, true, (128407/1000000)⟩, ⟨126, true, (144283/1000000)⟩, ⟨139, true, (125831/1000000)⟩, ⟨59, true, (144593/1000000)⟩, ⟨357, true, (31307/200000)⟩, ⟨138, true, (110569/500000)⟩, ⟨356, true, (176819/1000000)⟩, ⟨358, true, (61251/500000)⟩, ⟨489, true, (178191/500000)⟩, ⟨278, true, (85503/250000)⟩, ⟨248, true, (356193/1000000)⟩, ⟨14, true, (351941/1000000)⟩, ⟨39, true, (175013/500000)⟩, ⟨13, true, (352209/1000000)⟩, ⟨35, true, (178353/250000)⟩, ⟨58, true, (452789/1000000)⟩, ⟨137, true, (99547/500000)⟩, ⟨17, true, (165941/1000000)⟩, ⟨579, true, (16003/125000)⟩, ⟨478, true, (85191/500000)⟩, ⟨347, true, (1233/6250)⟩, ⟨16, true, (166209/1000000)⟩, ⟨56, true, (355483/1000000)⟩, ⟨179, true, (96487/1000000)⟩, ⟨256, true, (125857/1000000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨158, false, (41010565819/50000000000)⟩, ⟨489, false, (686830207767/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨349, false, (205312915347/250000000000)⟩, ⟨134, false, (875785981359/1000000000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨14, false, (188151/250000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨38, false, (117859153473/250000000000)⟩, ⟨13, false, (164705692041/250000000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨345, true, (124609/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 27, 30, 32, 33, 34, 35, 36, 37, 41, 42, 43, 44, 48, 49, 53, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 38, [80, 34, 16], ⟨235, true, (98919/250000)⟩⟩, ⟨.polynomial 84, [75, 11, 5], ⟨289, true, (100913/250000)⟩⟩, ⟨.polynomial 75, [32, 5, 63], ⟨349, true, (214277/500000)⟩⟩, ⟨.polynomial 45, [17, 6, 31], ⟨359, true, (422833/1000000)⟩⟩, ⟨.polynomial 46, [66, 33, 13], ⟨148, true, (37677/100000)⟩⟩, ⟨.polynomial 76, [65, 11, 14], ⟨158, true, (4241/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 22, 38, 92, 88, 18, 65], ⟨169, true, (26583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 76, 38, 93, 32, 24, 1], ⟨568, true, (99863/500000)⟩⟩]
def state68 : List Endpoint := [⟨568, true, (99863/500000)⟩, ⟨169, true, (26583/250000)⟩, ⟨158, true, (4241/12500)⟩, ⟨148, true, (37677/100000)⟩, ⟨359, true, (422833/1000000)⟩, ⟨349, true, (214277/500000)⟩, ⟨289, true, (100913/250000)⟩, ⟨235, true, (98919/250000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [61, 76, 89, 94, 29, 80, 3], ⟨146, true, (19651/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [60, 71, 36, 93, 97, 86, 20], ⟨267, true, (99337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [61, 72, 37, 94, 95, 81, 25], ⟨378, true, (65909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [59, 18, 88, 91, 100, 34, 32], ⟨16, true, (83109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [60, 19, 89, 92, 99, 34, 13], ⟨69, true, (16403/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [60, 82, 24, 93, 33, 84, 8], ⟨468, true, (170209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 83, 25, 94, 33, 3, 23], ⟨678, true, (2339/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [59, 43, 17, 91, 15, 88, 12], ⟨347, true, (197287/1000000)⟩⟩]
def state69 : List Endpoint := [⟨347, true, (197287/1000000)⟩, ⟨678, true, (2339/15625)⟩, ⟨468, true, (170209/1000000)⟩, ⟨69, true, (16403/100000)⟩, ⟨16, true, (83109/500000)⟩, ⟨378, true, (65909/500000)⟩, ⟨267, true, (99337/1000000)⟩, ⟨146, true, (19651/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [60, 44, 18, 92, 36, 80, 34], ⟨478, true, (170397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 79, 43, 1, 13, 80, 76], ⟨579, true, (5121/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [59, 79, 21, 2, 41, 39, 100], ⟨17, true, (165951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 77, 80, 2, 10, 24, 12], ⟨167, true, (77771/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 29, 26, 80, 36, 89, 88], ⟨367, true, (104587/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 79, 3, 27, 45, 106, 43], ⟨37, true, (351101/1000000)⟩⟩, ⟨.polynomial 52, [46, 75], ⟨58, true, (56599/125000)⟩⟩, ⟨.polynomial 53, [2, 58], ⟨35, true, (356707/500000)⟩⟩]
def state70 : List Endpoint := [⟨35, true, (356707/500000)⟩, ⟨58, true, (56599/125000)⟩, ⟨37, true, (351101/1000000)⟩, ⟨367, true, (104587/1000000)⟩, ⟨167, true, (77771/500000)⟩, ⟨17, true, (165951/1000000)⟩, ⟨579, true, (5121/40000)⟩, ⟨478, true, (170397/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨35, true, (356707/500000)⟩, ⟨58, true, (56599/125000)⟩, ⟨37, true, (351101/1000000)⟩, ⟨367, true, (104587/1000000)⟩, ⟨167, true, (77771/500000)⟩, ⟨17, true, (165951/1000000)⟩, ⟨579, true, (5121/40000)⟩, ⟨478, true, (170397/1000000)⟩, ⟨678, true, (2339/15625)⟩, ⟨468, true, (170209/1000000)⟩, ⟨69, true, (16403/100000)⟩, ⟨16, true, (83109/500000)⟩, ⟨267, true, (99337/1000000)⟩, ⟨146, true, (19651/50000)⟩, ⟨568, true, (99863/500000)⟩, ⟨289, true, (100913/250000)⟩, ⟨235, true, (98919/250000)⟩, ⟨379, true, (69137/500000)⟩, ⟨578, true, (33223/250000)⟩, ⟨247, true, (8123/50000)⟩, ⟨178, true, (28347/250000)⟩, ⟨59, true, (144593/1000000)⟩, ⟨357, true, (31307/200000)⟩, ⟨358, true, (61251/500000)⟩, ⟨179, true, (96487/1000000)⟩, ⟨256, true, (125857/1000000)⟩, ⟨567, true, (101977/1000000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨128, false, (12906481633/15625000000)⟩, ⟨259, false, (187957/250000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (876189434107/1000000000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨15, false, (164705692041/250000000000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨34, false, (825398243027/1000000000000)⟩, ⟨25, false, (164731007771/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (24837141681/200000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (67399879881/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (107071/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 22, 23, 27, 30, 32, 33, 37, 38, 41, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 56, [66, 11, 50], ⟨13, true, (176109/500000)⟩⟩, ⟨.polynomial 57, [67, 11, 50], ⟨39, true, (35003/100000)⟩⟩, ⟨.polynomial 58, [66, 7, 48], ⟨14, true, (351951/1000000)⟩⟩, ⟨.polynomial 60, [60, 57, 12], ⟨248, true, (356209/1000000)⟩⟩, ⟨.polynomial 61, [29, 58, 18], ⟨258, true, (418583/1000000)⟩⟩, ⟨.polynomial 63, [17, 59, 13], ⟨278, true, (342033/1000000)⟩⟩, ⟨.polynomial 79, [28, 23, 12], ⟨359, true, (211417/500000)⟩⟩, ⟨.polynomial 65, [53, 14, 27], ⟨148, true, (75357/200000)⟩⟩]
def state71 : List Endpoint := [⟨148, true, (75357/200000)⟩, ⟨359, true, (211417/500000)⟩, ⟨278, true, (342033/1000000)⟩, ⟨258, true, (418583/1000000)⟩, ⟨248, true, (356209/1000000)⟩, ⟨14, true, (351951/1000000)⟩, ⟨39, true, (35003/100000)⟩, ⟨13, true, (176109/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 67, [52, 34, 12], ⟨156, true, (350519/1000000)⟩⟩, ⟨.polynomial 85, [27, 15, 51], ⟨589, true, (353917/1000000)⟩⟩, ⟨.polynomial 1, [10, 72, 9, 31, 48], ⟨15, true, (35613/250000)⟩⟩, ⟨.polynomial 8, [11, 67, 74, 27, 52], ⟨357, true, (19567/125000)⟩⟩, ⟨.polynomial 9, [12, 55, 1, 5, 41], ⟨59, true, (144599/1000000)⟩⟩, ⟨.polynomial 10, [12, 56, 75, 64, 50], ⟨139, true, (125833/1000000)⟩⟩, ⟨.polynomial 86, [69, 4, 29, 57, 45], ⟨189, true, (9371/100000)⟩⟩, ⟨.polynomial 13, [73, 81, 28, 83, 72, 14, 55], ⟨126, true, (4509/31250)⟩⟩]
def state72 : List Endpoint := [⟨126, true, (4509/31250)⟩, ⟨189, true, (9371/100000)⟩, ⟨139, true, (125833/1000000)⟩, ⟨59, true, (144599/1000000)⟩, ⟨357, true, (19567/125000)⟩, ⟨15, true, (35613/250000)⟩, ⟨589, true, (353917/1000000)⟩, ⟨156, true, (350519/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 71, [58, 74, 1, 35, 40, 12, 48], ⟨178, true, (7087/62500)⟩⟩, ⟨.polynomial 72, [70, 71, 30, 76, 67, 13, 47], ⟨346, true, (144629/1000000)⟩⟩, ⟨.polynomial 73, [74, 10, 12, 66, 13, 64, 51], ⟨578, true, (132899/1000000)⟩⟩, ⟨.polynomial 25, [42, 30, 20, 69, 84, 10, 58], ⟨168, true, (183079/1000000)⟩⟩, ⟨.polynomial 28, [20, 44, 9, 37, 19, 26, 49], ⟨79, true, (76323/500000)⟩⟩, ⟨.polynomial 29, [21, 63, 44, 0, 86, 27, 57], ⟨379, true, (5531/40000)⟩⟩, ⟨.polynomial 44, [6, 76, 2], ⟨128, true, (420367/1000000)⟩⟩, ⟨.polynomial 46, [69, 30, 6], ⟨148, true, (376789/1000000)⟩⟩]
def state73 : List Endpoint := [⟨148, true, (376789/1000000)⟩, ⟨128, true, (420367/1000000)⟩, ⟨379, true, (5531/40000)⟩, ⟨79, true, (76323/500000)⟩, ⟨168, true, (183079/1000000)⟩, ⟨578, true, (132899/1000000)⟩, ⟨346, true, (144629/1000000)⟩, ⟨178, true, (7087/62500)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨148, true, (376789/1000000)⟩, ⟨128, true, (420367/1000000)⟩, ⟨379, true, (5531/40000)⟩, ⟨578, true, (132899/1000000)⟩, ⟨346, true, (144629/1000000)⟩, ⟨126, true, (4509/31250)⟩, ⟨139, true, (125833/1000000)⟩, ⟨59, true, (144599/1000000)⟩, ⟨357, true, (19567/125000)⟩, ⟨248, true, (356209/1000000)⟩, ⟨14, true, (351951/1000000)⟩, ⟨39, true, (35003/100000)⟩, ⟨13, true, (176109/500000)⟩, ⟨35, true, (356707/500000)⟩, ⟨37, true, (351101/1000000)⟩, ⟨367, true, (104587/1000000)⟩, ⟨579, true, (5121/40000)⟩, ⟨358, true, (61251/500000)⟩, ⟨589, false, (691234388263/1000000000000)⟩, ⟨148, false, (5971647477/8000000000)⟩, ⟨135, false, (875391/1000000)⟩, ⟨123, false, (82353547507/125000000000)⟩, ⟨234, false, (164535866187/250000000000)⟩, ⟨58, false, (174673972133/200000000000)⟩, ⟨39, false, (51453917727/62500000000)⟩, ⟨35, false, (875391/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107071/200000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 5, 6, 8, 10, 11, 12, 20, 21, 22, 23, 24, 26, 27, 30, 47, 51, 52, 53, 58, 59, 60, 62, 63, 66, 67, 69, 70, 71, 74, 76, 78, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [25, 8, 40, 14, 39, 6, 27], ⟨179, true, (12061/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [23, 5, 36, 38, 44, 13, 11], ⟨16, true, (8311/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [24, 6, 37, 39, 36, 10, 32], ⟨567, true, (50989/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [24, 34, 8, 40, 12, 35, 3], ⟨468, true, (85107/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [22, 30, 20, 7, 17, 45, 15], ⟨37, true, (351103/1000000)⟩⟩, ⟨.polynomial 53, [20, 2], ⟨35, true, (142683/200000)⟩⟩, ⟨.polynomial 56, [48, 4, 37], ⟨13, true, (17611/50000)⟩⟩, ⟨.polynomial 60, [42, 40, 3], ⟨248, true, (178107/500000)⟩⟩]
def state74 : List Endpoint := [⟨248, true, (178107/500000)⟩, ⟨13, true, (17611/50000)⟩, ⟨35, true, (142683/200000)⟩, ⟨37, true, (351103/1000000)⟩, ⟨468, true, (85107/500000)⟩, ⟨567, true, (50989/500000)⟩, ⟨16, true, (8311/50000)⟩, ⟨179, true, (12061/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 1, [2, 47, 1, 15, 32], ⟨15, true, (28491/200000)⟩⟩, ⟨.polynomial 28, [3, 8, 0, 11, 2, 25, 29], ⟨79, true, (19081/125000)⟩⟩, ⟨.polynomial 29, [4, 36, 27, 0, 51, 26, 33], ⟨379, true, (34569/250000)⟩⟩, ⟨.polynomial 30, [47, 37, 12, 39, 3, 10, 30], ⟨279, true, (41279/250000)⟩⟩, ⟨.polynomial 45, [20, 1, 28], ⟨359, true, (422837/1000000)⟩⟩]
def state75 : List Endpoint := [⟨359, true, (422837/1000000)⟩, ⟨279, true, (41279/250000)⟩, ⟨379, true, (34569/250000)⟩, ⟨79, true, (19081/125000)⟩, ⟨15, true, (28491/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-142683/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-17611/50000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-178107/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-422837/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-41279/250000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-351103/1000000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (142683/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((142683/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (17611/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((17611/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (178107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((178107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨359, true, (422837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((422837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (41279/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((41279/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (351103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((351103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((61869/500000),(2369/5000)), ((4943/40000),(463247/1000000)), ((283861/500000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(87511/100000)), ((536949/1000000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((288691/1000000),(138551/200000)), ((213497/500000),(156589/200000)), ((184613/250000),1), ((13051/100000),(117181/250000)), ((4943/40000),(226163/500000)), ((141689/200000),1)]

def box0 : Box := [((61849/500000),(94789/200000)), ((123563/1000000),(92741/200000)), ((283669/500000),(437651/500000)), ((67003/125000),(875391/1000000)), ((107071/200000),(875391/1000000)), ((107071/200000),(438151/500000)), ((22101/62500),(645701/1000000)), ((61849/500000),(189737/500000)), ((11483/40000),(693183/1000000)), ((426333/1000000),(783091/1000000)), ((368813/500000),1), ((12959/100000),(468957/1000000)), ((123563/1000000),(226277/500000)), ((706893/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(12959/100000)⟩, ⟨1,2,true,(283669/500000)⟩, ⟨2,0,false,(94789/200000)⟩, ⟨3,3,true,(67003/125000)⟩, ⟨3,11,false,(468957/1000000)⟩, ⟨4,2,false,(437651/500000)⟩, ⟨4,10,true,(368813/500000)⟩, ⟨5,12,false,(226277/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61849/500000),(94789/200000)), ((123563/1000000),(463553/1000000)), ((283669/500000),(437651/500000)), ((67003/125000),(875391/1000000)), ((107071/200000),(875391/1000000)), ((107071/200000),(438151/500000)), ((176831/500000),(645603/1000000)), ((123713/1000000),(189591/500000)), ((288679/1000000),(693183/1000000)), ((426333/1000000),(2447/3125)), ((368813/500000),1), ((12959/100000),(468957/1000000)), ((123563/1000000),(226277/500000)), ((353589/500000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(353589/500000)⟩, ⟨7,7,true,(123713/1000000)⟩, ⟨8,6,false,(645603/1000000)⟩, ⟨9,8,true,(288679/1000000)⟩, ⟨10,9,false,(2447/3125)⟩, ⟨11,7,false,(189591/500000)⟩, ⟨12,1,false,(463553/1000000)⟩, ⟨12,6,true,(176831/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123713/1000000),(94789/200000)), ((4943/40000),(463553/1000000)), ((283669/500000),(437651/500000)), ((67003/125000),(875391/1000000)), ((107071/200000),(437651/500000)), ((67003/125000),(876287/1000000)), ((176831/500000),(645603/1000000)), ((123713/1000000),(189591/500000)), ((288679/1000000),(693039/1000000)), ((426879/1000000),(2447/3125)), ((368813/500000),1), ((12959/100000),(468957/1000000)), ((4943/40000),(226277/500000)), ((353589/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(693039/1000000)⟩, ⟨14,9,true,(426879/1000000)⟩, ⟨15,5,true,(67003/125000)⟩, ⟨16,4,false,(437651/500000)⟩, ⟨17,0,true,(123713/1000000)⟩, ⟨18,5,false,(876287/1000000)⟩, ⟨19,12,true,(4943/40000)⟩, ⟨20,1,true,(4943/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123713/1000000),(473889/1000000)), ((4943/40000),(463553/1000000)), ((141891/250000),(875163/1000000)), ((53677/100000),(437651/500000)), ((67003/125000),(437651/500000)), ((67003/125000),(876287/1000000)), ((176831/500000),(645603/1000000)), ((123713/1000000),(189591/500000)), ((288679/1000000),(693039/1000000)), ((426879/1000000),(2447/3125)), ((368813/500000),1), ((130331/1000000),(468863/1000000)), ((4943/40000),(226277/500000)), ((353589/500000),1)]
def cutGroup3 : List Cut := [⟨21,3,false,(437651/500000)⟩, ⟨21,4,true,(67003/125000)⟩, ⟨0,11,true,(130331/1000000)⟩, ⟨1,2,true,(141891/250000)⟩, ⟨2,0,false,(473889/1000000)⟩, ⟨3,3,true,(53677/100000)⟩, ⟨3,11,false,(468863/1000000)⟩, ⟨4,2,false,(875163/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123713/1000000),(473889/1000000)), ((4943/40000),(463553/1000000)), ((141891/250000),(875163/1000000)), ((53677/100000),(437651/500000)), ((67003/125000),(437651/500000)), ((67003/125000),(876287/1000000)), ((176831/500000),(129091/200000)), ((61869/500000),(47389/125000)), ((288691/1000000),(693039/1000000)), ((426879/1000000),(783003/1000000)), ((369101/500000),1), ((130331/1000000),(468863/1000000)), ((4943/40000),(90493/200000)), ((707777/1000000),1)]
def cutGroup4 : List Cut := [⟨4,10,true,(369101/500000)⟩, ⟨5,12,false,(90493/200000)⟩, ⟨6,13,true,(707777/1000000)⟩, ⟨7,7,true,(61869/500000)⟩, ⟨8,6,false,(129091/200000)⟩, ⟨9,8,true,(288691/1000000)⟩, ⟨10,9,false,(783003/1000000)⟩, ⟨11,7,false,(47389/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61869/500000),(473889/1000000)), ((4943/40000),(463341/1000000)), ((141891/250000),(875163/1000000)), ((53677/100000),(437651/500000)), ((67003/125000),(875163/1000000)), ((53677/100000),(438131/500000)), ((8843/25000),(129091/200000)), ((61869/500000),(47389/125000)), ((288691/1000000),(173227/250000)), ((426949/1000000),(783003/1000000)), ((369101/500000),1), ((130331/1000000),(468863/1000000)), ((4943/40000),(90493/200000)), ((707777/1000000),1)]
def cutGroup5 : List Cut := [⟨12,1,false,(463341/1000000)⟩, ⟨12,6,true,(8843/25000)⟩, ⟨13,8,false,(173227/250000)⟩, ⟨14,9,true,(426949/1000000)⟩, ⟨15,5,true,(53677/100000)⟩, ⟨16,4,false,(875163/1000000)⟩, ⟨17,0,true,(61869/500000)⟩, ⟨18,5,false,(438131/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61869/500000),(2369/5000)), ((4943/40000),(463341/1000000)), ((283861/500000),(87511/100000)), ((536949/1000000),(875163/1000000)), ((53677/100000),(875163/1000000)), ((53677/100000),(438131/500000)), ((8843/25000),(129091/200000)), ((61869/500000),(47389/125000)), ((288691/1000000),(173227/250000)), ((426949/1000000),(783003/1000000)), ((369101/500000),1), ((13051/100000),(117181/250000)), ((4943/40000),(90493/200000)), ((707777/1000000),1)]
def cutGroup6 : List Cut := [⟨21,3,false,(875163/1000000)⟩, ⟨21,4,true,(53677/100000)⟩, ⟨0,11,true,(13051/100000)⟩, ⟨1,2,true,(283861/500000)⟩, ⟨2,0,false,(2369/5000)⟩, ⟨3,3,true,(536949/1000000)⟩, ⟨3,11,false,(117181/250000)⟩, ⟨4,2,false,(87511/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61869/500000),(2369/5000)), ((4943/40000),(463247/1000000)), ((283861/500000),(87511/100000)), ((536949/1000000),(875163/1000000)), ((53677/100000),(875163/1000000)), ((53677/100000),(438131/500000)), ((353757/1000000),(645403/1000000)), ((61869/500000),(75801/200000)), ((288691/1000000),(173227/250000)), ((426949/1000000),(156589/200000)), ((184613/250000),1), ((13051/100000),(117181/250000)), ((4943/40000),(226163/500000)), ((141689/200000),1)]
def cutGroup7 : List Cut := [⟨4,10,true,(184613/250000)⟩, ⟨5,12,false,(226163/500000)⟩, ⟨6,13,true,(141689/200000)⟩, ⟨8,6,false,(645403/1000000)⟩, ⟨10,9,false,(156589/200000)⟩, ⟨11,7,false,(75801/200000)⟩, ⟨12,1,false,(463247/1000000)⟩, ⟨12,6,true,(353757/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨13,8,false,(138551/200000)⟩, ⟨14,9,true,(213497/500000)⟩, ⟨15,5,true,(536949/1000000)⟩, ⟨16,4,false,(87511/100000)⟩, ⟨21,3,false,(87511/100000)⟩, ⟨21,4,true,(536949/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact coordinate_bounds p hbox hs hstate75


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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFQ hBPR hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmppmpmpmm
