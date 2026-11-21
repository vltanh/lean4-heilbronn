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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmpmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3910470599123/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1773552988347/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((128608479/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((56342363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-596379739393/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1755263195759/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1680690739839/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1202413337/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6184928426431/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1476898195759/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((39841350593/502000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (41860737913/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52049997071/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨24, false, (20644536915387/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1665418053/15750250000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5750371006719/15687500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (3218583499/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((3218583499/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (41860737913/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((41860737913/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10381324873/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10381324873/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52049997071/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52049997071/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52078164291/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52078164291/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (26125903022447/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((26125903022447/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (20481775290387/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20481775290387/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (20644536915387/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((20644536915387/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1665418053/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1665418053/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26606593/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26606593/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (7273781/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-7273781/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5750371006719/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5750371006719/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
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
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (-1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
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
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 80, 73], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [62, 57, 42], ⟨245, true, (291739/1000000)⟩⟩, ⟨.polynomial 2, [12, 62, 39], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [85, 71, 82, 76, 20], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [71, 63, 68, 66, 10], ⟨234, true, (109527/1000000)⟩⟩, ⟨.polynomial 5, [67, 61, 66, 62, 16], ⟨126, true, (4467/31250)⟩⟩, ⟨.polynomial 6, [67, 60, 64, 62, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [93, 54, 89, 71, 21], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (4467/31250)⟩, ⟨234, true, (109527/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨127, false, (100899/200000)⟩, ⟨245, true, (291739/1000000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [90, 54, 4, 56, 30], ⟨356, true, (180699/1000000)⟩⟩, ⟨.polynomial 9, [57, 53, 56, 55, 8], ⟨138, true, (114847/1000000)⟩⟩, ⟨.polynomial 10, [92, 42, 82, 1, 28], ⟨357, true, (31261/200000)⟩⟩, ⟨.polynomial 11, [84, 58, 82, 2, 34], ⟨568, true, (86339/500000)⟩⟩, ⟨.polynomial 12, [84, 0, 83, 44, 30], ⟨578, true, (19359/125000)⟩⟩, ⟨.polynomial 13, [97, 49, 83, 75, 34], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 14, [95, 47, 84, 62, 33], ⟨139, true, (56999/500000)⟩⟩, ⟨.polynomial 15, [75, 43, 66, 52, 12], ⟨478, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (102863/1000000)⟩, ⟨139, true, (56999/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (19359/125000)⟩, ⟨568, true, (86339/500000)⟩, ⟨357, true, (31261/200000)⟩, ⟨138, true, (114847/1000000)⟩, ⟨356, true, (180699/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 56, 87, 65, 36], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 17, [75, 50, 3, 56, 24], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [68, 86, 56, 10, 64, 92, 34], ⟨346, true, (6387/50000)⟩⟩, ⟨.polynomial 19, [67, 87, 54, 11, 65, 90, 35], ⟨356, true, (18719/100000)⟩⟩, ⟨.polynomial 20, [47, 15, 63, 82, 5, 80, 29], ⟨137, true, (15193/125000)⟩⟩, ⟨.polynomial 21, [102, 77, 67, 106, 17, 78, 35], ⟨16, true, (59587/500000)⟩⟩, ⟨.polynomial 22, [98, 12, 90, 72, 96, 68, 44], ⟨468, true, (120833/1000000)⟩⟩, ⟨.polynomial 23, [96, 13, 91, 71, 94, 69, 45], ⟨568, true, (110513/500000)⟩⟩]
def state2 : List Endpoint := [⟨568, true, (110513/500000)⟩, ⟨468, true, (120833/1000000)⟩, ⟨16, true, (59587/500000)⟩, ⟨137, true, (15193/125000)⟩, ⟨356, true, (18719/100000)⟩, ⟨346, true, (6387/50000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 70, 80, 74, 85, 72, 37], ⟨456, true, (181129/1000000)⟩⟩, ⟨.polynomial 25, [86, 4, 78, 75, 85, 71, 38], ⟨467, true, (121777/1000000)⟩⟩, ⟨.polynomial 26, [8, 92, 12, 7, 84, 72, 36], ⟨369, true, (9817/100000)⟩⟩, ⟨.polynomial 27, [112, 70, 82, 105, 99, 90, 30], ⟨27, true, (6461/62500)⟩⟩, ⟨.polynomial 28, [93, 10, 71, 90, 91, 65, 33], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 29, [12, 98, 100, 74, 21, 61, 52], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 30, [92, 56, 12, 83, 16, 4, 39], ⟨167, true, (97509/1000000)⟩⟩, ⟨.polynomial 31, [93, 57, 68, 24, 91, 60, 33], ⟨127, true, (77271/500000)⟩⟩]
def state3 : List Endpoint := [⟨127, true, (77271/500000)⟩, ⟨167, true, (97509/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨27, true, (6461/62500)⟩, ⟨369, true, (9817/100000)⟩, ⟨467, true, (121777/1000000)⟩, ⟨456, true, (181129/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨127, true, (77271/500000)⟩, ⟨167, true, (97509/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨27, true, (6461/62500)⟩, ⟨369, true, (9817/100000)⟩, ⟨467, true, (121777/1000000)⟩, ⟨456, true, (181129/1000000)⟩, ⟨568, true, (110513/500000)⟩, ⟨468, true, (120833/1000000)⟩, ⟨16, true, (59587/500000)⟩, ⟨356, true, (18719/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨139, true, (56999/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (19359/125000)⟩, ⟨357, true, (31261/200000)⟩, ⟨138, true, (114847/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (4467/31250)⟩, ⟨36, true, (103239/1000000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52049997071/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨24, false, (20644536915387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 69, 71, 72, 74, 75, 77, 78, 80, 81, 82, 84, 85, 87, 88, 90, 93, 94, 96, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 114, 115, 116, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 76, 65], ⟨25, true, (9043/31250)⟩⟩, ⟨.polynomial 33, [45, 77, 19], ⟨37, false, (62719/100000)⟩⟩, ⟨.polynomial 34, [24, 12, 61], ⟨13, true, (315413/1000000)⟩⟩, ⟨.polynomial 35, [25, 76, 61], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [83, 76, 13], ⟨48, true, (306833/1000000)⟩⟩, ⟨.polynomial 37, [76, 71, 16], ⟨235, true, (37319/100000)⟩⟩, ⟨.polynomial 38, [74, 72, 13], ⟨245, true, (367129/1000000)⟩⟩, ⟨.polynomial 39, [75, 71, 13], ⟨247, true, (307777/1000000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (307777/1000000)⟩, ⟨245, true, (367129/1000000)⟩, ⟨235, true, (37319/100000)⟩, ⟨48, true, (306833/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (315413/1000000)⟩, ⟨37, false, (62719/100000)⟩, ⟨25, true, (9043/31250)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [73, 11, 56], ⟨259, true, (64069/200000)⟩⟩, ⟨.polynomial 41, [73, 72, 11], ⟨278, true, (140159/500000)⟩⟩, ⟨.polynomial 42, [63, 16, 11], ⟨146, true, (156143/500000)⟩⟩, ⟨.polynomial 43, [64, 25, 58], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 44, [64, 29, 59], ⟨158, true, (42609/125000)⟩⟩, ⟨.polynomial 45, [8, 59], ⟨248, true, (54739/500000)⟩⟩, ⟨.polynomial 46, [11, 12], ⟨17, true, (30509/250000)⟩⟩, ⟨.polynomial 47, [9, 47], ⟨234, true, (60739/500000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (60739/500000)⟩, ⟨17, true, (30509/250000)⟩, ⟨248, true, (54739/500000)⟩, ⟨158, true, (42609/125000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (156143/500000)⟩, ⟨278, true, (140159/500000)⟩, ⟨259, true, (64069/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 27, 93, 38, 90, 31, 67], ⟨169, true, (99683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 35, 93, 13, 91, 32, 68], ⟨179, true, (95227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 77, 28, 40, 13, 79, 6], ⟨468, true, (153769/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [61, 72, 4, 97, 39, 80, 38], ⟨378, true, (96217/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 70, 93, 96, 15, 75, 1], ⟨478, true, (14207/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [60, 71, 94, 97, 96, 29], ⟨578, true, (163511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 30, 94, 99, 103, 42], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 31, 95, 100, 107, 17, 93], ⟨236, true, (122729/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (122729/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (163511/1000000)⟩, ⟨478, true, (14207/100000)⟩, ⟨378, true, (96217/1000000)⟩, ⟨468, true, (153769/1000000)⟩, ⟨179, true, (95227/1000000)⟩, ⟨169, true, (99683/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [62, 32, 96, 101, 68, 37], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [63, 33, 97, 102, 62, 12], ⟨168, false, (397239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 85, 47, 2, 16, 6, 73], ⟨678, true, (120091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 86, 48, 3, 30, 84, 9], ⟨679, true, (2481/25000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 86, 92, 4, 111, 25, 13], ⟨16, true, (1341/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [61, 36, 95, 97, 96, 20], ⟨269, true, (34179/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [62, 37, 96, 98, 61, 86], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [63, 38, 97, 99, 61, 85], ⟨469, false, (627687/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨269, true, (34179/250000)⟩, ⟨16, true, (1341/10000)⟩, ⟨679, true, (2481/25000)⟩, ⟨678, true, (120091/1000000)⟩, ⟨168, false, (397239/1000000)⟩, ⟨356, false, (473389/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 21, 53, 100, 102, 93, 51], ⟨368, true, (47659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,3, true⟩, [64, 86, 33, 25, 69, 67], ⟨237, false, (294981/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 87, 34, 26, 18, 96], ⟨347, true, (21963/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 88, 35, 27, 105, 96, 54], ⟨378, true, (100671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [67, 89, 36, 28, 103, 48], ⟨479, true, (2159/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 0, 94, 2, 34, 117, 111], ⟨17, true, (4473/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 1, 95, 3, 97, 27, 21], ⟨167, true, (119177/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 0, 45, 92, 93, 90, 88], ⟨579, true, (6037/50000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (6037/50000)⟩, ⟨167, true, (119177/1000000)⟩, ⟨17, true, (4473/31250)⟩, ⟨479, true, (2159/20000)⟩, ⟨378, true, (100671/1000000)⟩, ⟨347, true, (21963/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47659/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (6037/50000)⟩, ⟨167, true, (119177/1000000)⟩, ⟨17, true, (4473/31250)⟩, ⟨479, true, (2159/20000)⟩, ⟨378, true, (100671/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47659/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨269, true, (34179/250000)⟩, ⟨16, true, (1341/10000)⟩, ⟨679, true, (2481/25000)⟩, ⟨678, true, (120091/1000000)⟩, ⟨168, false, (397239/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (122729/1000000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (163511/1000000)⟩, ⟨478, true, (14207/100000)⟩, ⟨468, true, (153769/1000000)⟩, ⟨179, true, (95227/1000000)⟩, ⟨248, true, (54739/500000)⟩, ⟨247, true, (307777/1000000)⟩, ⟨245, true, (367129/1000000)⟩, ⟨25, true, (9043/31250)⟩, ⟨279, true, (26869/200000)⟩, ⟨369, true, (9817/100000)⟩, ⟨467, true, (121777/1000000)⟩, ⟨568, true, (110513/500000)⟩, ⟨356, true, (18719/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (4467/31250)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52049997071/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 32, 33, 39, 43, 45, 46, 48, 51, 52, 53, 56, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 11, 3, 27, 72, 34, 32], ⟨127, true, (199423/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [37, 2, 58, 60, 25, 83, 82], ⟨27, true, (64589/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 58, 19, 61, 31, 66, 8], ⟨367, true, (5199/50000)⟩⟩, ⟨.polynomial 48, [0, 60], ⟨35, true, (70383/100000)⟩⟩, ⟨.polynomial 49, [61, 16], ⟨58, true, (719941/1000000)⟩⟩, ⟨.polynomial 50, [73, 6], ⟨124, true, (719027/1000000)⟩⟩, ⟨.polynomial 51, [74, 17], ⟨249, true, (69909/100000)⟩⟩, ⟨.polynomial 52, [5, 84, 76], ⟨25, true, (157589/500000)⟩⟩]
def state9 : List Endpoint := [⟨25, true, (157589/500000)⟩, ⟨249, true, (69909/100000)⟩, ⟨124, true, (719027/1000000)⟩, ⟨58, true, (719941/1000000)⟩, ⟨35, true, (70383/100000)⟩, ⟨367, true, (5199/50000)⟩, ⟨27, true, (64589/500000)⟩, ⟨127, true, (199423/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [24, 18, 72], ⟨13, true, (82919/250000)⟩⟩, ⟨.polynomial 54, [25, 84, 6], ⟨37, true, (75389/250000)⟩⟩, ⟨.polynomial 55, [89, 12, 70], ⟨14, true, (20571/62500)⟩⟩, ⟨.polynomial 56, [91, 85, 30], ⟨48, true, (339769/1000000)⟩⟩, ⟨.polynomial 57, [27, 82, 41], ⟨235, true, (402919/1000000)⟩⟩, ⟨.polynomial 58, [28, 47, 77], ⟨123, true, (358673/1000000)⟩⟩, ⟨.polynomial 59, [29, 82, 11], ⟨237, true, (319709/1000000)⟩⟩, ⟨.polynomial 60, [30, 24, 41], ⟨239, true, (71523/200000)⟩⟩]
def state10 : List Endpoint := [⟨239, true, (71523/200000)⟩, ⟨237, true, (319709/1000000)⟩, ⟨123, true, (358673/1000000)⟩, ⟨235, true, (402919/1000000)⟩, ⟨48, true, (339769/1000000)⟩, ⟨14, true, (20571/62500)⟩, ⟨37, true, (75389/250000)⟩, ⟨13, true, (82919/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [85, 15, 75], ⟨125, true, (385423/1000000)⟩⟩, ⟨.polynomial 62, [86, 42, 17], ⟨259, true, (69617/200000)⟩⟩, ⟨.polynomial 63, [78, 45, 19], ⟨146, true, (166977/500000)⟩⟩, ⟨.polynomial 64, [79, 37, 75], ⟨148, true, (32807/100000)⟩⟩, ⟨.polynomial 65, [79, 77, 21], ⟨156, true, (305177/1000000)⟩⟩, ⟨.polynomial 66, [78, 21, 32], ⟨569, true, (15649/50000)⟩⟩, ⟨.polynomial 67, [105, 17, 14, 55, 76], ⟨28, true, (111341/1000000)⟩⟩, ⟨.polynomial 3, [19, 97, 56, 101, 71], ⟨36, true, (105619/1000000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (105619/1000000)⟩, ⟨28, true, (111341/1000000)⟩, ⟨569, true, (15649/50000)⟩, ⟨156, true, (305177/1000000)⟩, ⟨148, true, (32807/100000)⟩, ⟨146, true, (166977/500000)⟩, ⟨259, true, (69617/200000)⟩, ⟨125, true, (385423/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [10, 45, 97, 18, 63], ⟨234, true, (64233/500000)⟩⟩, ⟨.polynomial 5, [19, 95, 96, 8, 69], ⟨126, true, (7443/50000)⟩⟩, ⟨.polynomial 7, [109, 57, 22, 99, 72], ⟨38, true, (98997/1000000)⟩⟩, ⟨.polynomial 9, [92, 33, 58, 91, 41], ⟨138, true, (31479/250000)⟩⟩, ⟨.polynomial 68, [3, 8, 22, 94, 66], ⟨248, true, (15547/125000)⟩⟩, ⟨.polynomial 10, [25, 86, 106, 58, 78], ⟨357, true, (159221/1000000)⟩⟩, ⟨.polynomial 12, [107, 58, 25, 87, 79], ⟨578, true, (168147/1000000)⟩⟩, ⟨.polynomial 13, [113, 61, 107, 25, 83], ⟨129, true, (50437/500000)⟩⟩]
def state12 : List Endpoint := [⟨129, true, (50437/500000)⟩, ⟨578, true, (168147/1000000)⟩, ⟨357, true, (159221/1000000)⟩, ⟨248, true, (15547/125000)⟩, ⟨138, true, (31479/250000)⟩, ⟨38, true, (98997/1000000)⟩, ⟨126, true, (7443/50000)⟩, ⟨234, true, (64233/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [23, 90, 108, 97, 82], ⟨139, true, (121421/1000000)⟩⟩, ⟨.polynomial 16, [6, 95, 28, 99, 84], ⟨358, true, (20229/200000)⟩⟩, ⟨.polynomial 17, [27, 92, 2, 95, 74], ⟨149, true, (98801/1000000)⟩⟩, ⟨.polynomial 19, [100, 109, 14, 8, 99, 30, 82], ⟨356, true, (194501/1000000)⟩⟩, ⟨.polynomial 20, [56, 11, 99, 30, 3, 58, 78], ⟨137, true, (26577/200000)⟩⟩, ⟨.polynomial 69, [13, 106, 34, 29, 27, 107, 83], ⟨67, true, (23453/250000)⟩⟩, ⟨.polynomial 23, [116, 10, 112, 103, 33, 102, 91], ⟨568, true, (229361/1000000)⟩⟩, ⟨.polynomial 24, [62, 103, 109, 106, 110, 104, 84], ⟨456, true, (191753/1000000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (191753/1000000)⟩, ⟨568, true, (229361/1000000)⟩, ⟨67, true, (23453/250000)⟩, ⟨137, true, (26577/200000)⟩, ⟨356, true, (194501/1000000)⟩, ⟨149, true, (98801/1000000)⟩, ⟨358, true, (20229/200000)⟩, ⟨139, true, (121421/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨456, true, (191753/1000000)⟩, ⟨568, true, (229361/1000000)⟩, ⟨67, true, (23453/250000)⟩, ⟨137, true, (26577/200000)⟩, ⟨356, true, (194501/1000000)⟩, ⟨149, true, (98801/1000000)⟩, ⟨358, true, (20229/200000)⟩, ⟨139, true, (121421/1000000)⟩, ⟨129, true, (50437/500000)⟩, ⟨578, true, (168147/1000000)⟩, ⟨357, true, (159221/1000000)⟩, ⟨248, true, (15547/125000)⟩, ⟨138, true, (31479/250000)⟩, ⟨38, true, (98997/1000000)⟩, ⟨126, true, (7443/50000)⟩, ⟨36, true, (105619/1000000)⟩, ⟨28, true, (111341/1000000)⟩, ⟨569, true, (15649/50000)⟩, ⟨148, true, (32807/100000)⟩, ⟨146, true, (166977/500000)⟩, ⟨259, true, (69617/200000)⟩, ⟨239, true, (71523/200000)⟩, ⟨237, true, (319709/1000000)⟩, ⟨235, true, (402919/1000000)⟩, ⟨48, true, (339769/1000000)⟩, ⟨14, true, (20571/62500)⟩, ⟨25, true, (157589/500000)⟩, ⟨249, true, (69909/100000)⟩, ⟨124, true, (719027/1000000)⟩, ⟨58, true, (719941/1000000)⟩, ⟨35, true, (70383/100000)⟩, ⟨367, true, (5199/50000)⟩, ⟨27, true, (64589/500000)⟩, ⟨127, true, (199423/1000000)⟩, ⟨167, true, (119177/1000000)⟩, ⟨17, true, (4473/31250)⟩, ⟨378, true, (100671/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨368, true, (47659/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨16, true, (1341/10000)⟩, ⟨678, true, (120091/1000000)⟩, ⟨168, false, (397239/1000000)⟩, ⟨179, true, (95227/1000000)⟩, ⟨247, true, (307777/1000000)⟩, ⟨245, true, (367129/1000000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 60, 62, 63, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 25, [81, 3, 78, 77, 45, 74, 56], ⟨467, true, (12743/100000)⟩⟩, ⟨.polynomial 28, [23, 6, 74, 29, 22, 71, 51], ⟨279, true, (6011/40000)⟩⟩, ⟨.polynomial 70, [78, 16, 13, 76, 84, 21, 45], ⟨234, true, (17769/125000)⟩⟩, ⟨.polynomial 71, [49, 47, 74, 36, 23, 73, 56], ⟨157, true, (97979/1000000)⟩⟩, ⟨.polynomial 72, [94, 5, 27, 87, 30, 42, 69], ⟨268, true, (101363/1000000)⟩⟩, ⟨.polynomial 34, [20, 46, 79], ⟨13, true, (332719/1000000)⟩⟩, ⟨.polynomial 35, [21, 8, 37], ⟨37, true, (303411/1000000)⟩⟩, ⟨.polynomial 73, [92, 9, 75], ⟨56, true, (69953/250000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (69953/250000)⟩, ⟨37, true, (303411/1000000)⟩, ⟨13, true, (332719/1000000)⟩, ⟨268, true, (101363/1000000)⟩, ⟨157, true, (97979/1000000)⟩, ⟨234, true, (17769/125000)⟩, ⟨279, true, (6011/40000)⟩, ⟨467, true, (12743/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [10, 91, 50], ⟨78, true, (306903/1000000)⟩⟩, ⟨.polynomial 38, [90, 89, 9], ⟨245, true, (377753/1000000)⟩⟩, ⟨.polynomial 39, [91, 88, 9], ⟨247, true, (31343/100000)⟩⟩, ⟨.polynomial 75, [90, 44, 7], ⟨125, true, (195201/500000)⟩⟩, ⟨.polynomial 41, [90, 7, 54], ⟨278, true, (157227/500000)⟩⟩, ⟨.polynomial 42, [83, 12, 47], ⟨146, true, (339607/1000000)⟩⟩, ⟨.polynomial 44, [10, 23, 81], ⟨158, true, (179563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [81, 94, 100, 47, 31, 74], ⟨78, false, (305449/500000)⟩⟩]
def state15 : List Endpoint := [⟨78, false, (305449/500000)⟩, ⟨158, true, (179563/500000)⟩, ⟨146, true, (339607/1000000)⟩, ⟨278, true, (157227/500000)⟩, ⟨125, true, (195201/500000)⟩, ⟨247, true, (31343/100000)⟩, ⟨245, true, (377753/1000000)⟩, ⟨78, true, (306903/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 20, 8, 31, 100, 23, 85], ⟨169, true, (102073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 27, 102, 10, 101, 24, 86], ⟨179, true, (19203/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [82, 92, 59, 33, 42, 94, 36], ⟨468, true, (165391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 93, 60, 34, 48, 25, 4], ⟨568, true, (1837/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 94, 61, 35, 11, 56, 87], ⟨678, true, (124699/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [81, 89, 23, 106, 45, 93, 2], ⟨478, true, (9377/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [82, 90, 24, 107, 51, 2], ⟨578, true, (169683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 3, 106, 15, 53, 36], ⟨36, true, (106283/1000000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (106283/1000000)⟩, ⟨578, true, (169683/1000000)⟩, ⟨478, true, (9377/62500)⟩, ⟨678, true, (124699/1000000)⟩, ⟨568, true, (1837/8000)⟩, ⟨468, true, (165391/1000000)⟩, ⟨179, true, (19203/200000)⟩, ⟨169, true, (102073/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [83, 4, 107, 16, 89, 30], ⟨356, false, (471393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [84, 5, 108, 17, 83, 10], ⟨168, false, (98651/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 5, 109, 28, 116, 48, 108], ⟨236, true, (127513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 101, 41, 0, 14, 63, 94], ⟨678, true, (25187/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 102, 42, 1, 26, 101, 10], ⟨679, true, (101653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [66, 60, 107, 2, 118, 23, 64], ⟨16, true, (17703/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [85, 30, 110, 111, 58, 18], ⟨126, true, (149531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 17, 0, 112, 113, 107, 43], ⟨368, true, (24123/250000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (24123/250000)⟩, ⟨126, true, (149531/1000000)⟩, ⟨16, true, (17703/125000)⟩, ⟨679, true, (101653/1000000)⟩, ⟨678, true, (25187/200000)⟩, ⟨236, true, (127513/1000000)⟩, ⟨168, false, (98651/250000)⟩, ⟨356, false, (471393/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨368, true, (24123/250000)⟩, ⟨126, true, (149531/1000000)⟩, ⟨16, true, (17703/125000)⟩, ⟨679, true, (101653/1000000)⟩, ⟨678, true, (25187/200000)⟩, ⟨236, true, (127513/1000000)⟩, ⟨168, false, (98651/250000)⟩, ⟨356, false, (471393/1000000)⟩, ⟨36, true, (106283/1000000)⟩, ⟨578, true, (169683/1000000)⟩, ⟨478, true, (9377/62500)⟩, ⟨568, true, (1837/8000)⟩, ⟨468, true, (165391/1000000)⟩, ⟨179, true, (19203/200000)⟩, ⟨169, true, (102073/1000000)⟩, ⟨146, true, (339607/1000000)⟩, ⟨247, true, (31343/100000)⟩, ⟨245, true, (377753/1000000)⟩, ⟨56, true, (69953/250000)⟩, ⟨13, true, (332719/1000000)⟩, ⟨157, true, (97979/1000000)⟩, ⟨234, true, (17769/125000)⟩, ⟨279, true, (6011/40000)⟩, ⟨467, true, (12743/100000)⟩, ⟨67, true, (23453/250000)⟩, ⟨356, true, (194501/1000000)⟩, ⟨149, true, (98801/1000000)⟩, ⟨358, true, (20229/200000)⟩, ⟨129, true, (50437/500000)⟩, ⟨138, true, (31479/250000)⟩, ⟨38, true, (98997/1000000)⟩, ⟨569, true, (15649/50000)⟩, ⟨14, true, (20571/62500)⟩, ⟨25, true, (157589/500000)⟩, ⟨249, true, (69909/100000)⟩, ⟨124, true, (719027/1000000)⟩, ⟨127, true, (199423/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 21, 22, 24, 26, 28, 29, 30, 31, 34, 36, 37, 38, 40, 44, 45, 49, 57, 58, 59, 60, 65, 69, 71, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [47, 63, 36, 16, 21, 70], ⟨347, true, (22611/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [48, 64, 37, 17, 76, 70, 30], ⟨378, true, (10477/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 65, 38, 18, 36, 28], ⟨479, true, (109507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [45, 0, 69, 2, 22, 35, 80], ⟨17, true, (37879/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 1, 70, 3, 71, 19, 18], ⟨167, true, (30707/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [44, 0, 28, 68, 69, 67, 36], ⟨579, true, (125807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [44, 9, 3, 29, 41, 7, 34], ⟨127, true, (209471/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [48, 2, 68, 27, 40, 89, 88], ⟨27, true, (67593/500000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (67593/500000)⟩, ⟨127, true, (209471/1000000)⟩, ⟨579, true, (125807/1000000)⟩, ⟨167, true, (30707/250000)⟩, ⟨17, true, (37879/250000)⟩, ⟨479, true, (109507/1000000)⟩, ⟨378, true, (10477/100000)⟩, ⟨347, true, (22611/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 68, 17, 28, 33, 75, 8], ⟨367, true, (52483/500000)⟩⟩, ⟨.polynomial 48, [0, 70], ⟨35, true, (44051/62500)⟩⟩, ⟨.polynomial 49, [71, 14], ⟨58, true, (145157/200000)⟩⟩, ⟨.polynomial 50, [82, 6], ⟨124, true, (361339/500000)⟩⟩, ⟨.polynomial 51, [83, 15], ⟨249, true, (701503/1000000)⟩⟩, ⟨.polynomial 52, [5, 91, 85], ⟨25, true, (160593/500000)⟩⟩, ⟨.polynomial 53, [22, 16, 81], ⟨13, true, (340907/1000000)⟩⟩, ⟨.polynomial 54, [23, 39, 6], ⟨37, true, (305061/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (305061/1000000)⟩, ⟨13, true, (340907/1000000)⟩, ⟨25, true, (160593/500000)⟩, ⟨249, true, (701503/1000000)⟩, ⟨124, true, (361339/500000)⟩, ⟨58, true, (145157/200000)⟩, ⟨35, true, (44051/62500)⟩, ⟨367, true, (52483/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [95, 12, 79], ⟨14, true, (84379/250000)⟩⟩, ⟨.polynomial 56, [97, 93, 29], ⟨48, true, (351391/1000000)⟩⟩, ⟨.polynomial 57, [23, 91, 43], ⟨235, true, (207507/500000)⟩⟩, ⟨.polynomial 59, [24, 90, 10], ⟨237, true, (325479/1000000)⟩⟩, ⟨.polynomial 61, [92, 13, 40], ⟨125, true, (8009/20000)⟩⟩, ⟨.polynomial 62, [93, 43, 15], ⟨259, true, (184541/500000)⟩⟩, ⟨.polynomial 63, [85, 45, 17], ⟨146, true, (171629/500000)⟩⟩, ⟨.polynomial 64, [86, 33, 83], ⟨148, true, (10501/31250)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (10501/31250)⟩, ⟨146, true, (171629/500000)⟩, ⟨259, true, (184541/500000)⟩, ⟨125, true, (8009/20000)⟩, ⟨237, true, (325479/1000000)⟩, ⟨235, true, (207507/500000)⟩, ⟨48, true, (351391/1000000)⟩, ⟨14, true, (84379/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [44, 85, 19], ⟨156, true, (313807/1000000)⟩⟩, ⟨.polynomial 66, [86, 19, 28], ⟨569, true, (16023/50000)⟩⟩, ⟨.polynomial 67, [109, 15, 12, 56, 84], ⟨28, true, (22657/200000)⟩⟩, ⟨.polynomial 3, [17, 103, 57, 45, 79], ⟨36, true, (106387/1000000)⟩⟩, ⟨.polynomial 5, [16, 101, 102, 7, 76], ⟨126, true, (75689/500000)⟩⟩, ⟨.polynomial 6, [103, 7, 16, 102, 77], ⟨269, true, (18037/125000)⟩⟩, ⟨.polynomial 7, [113, 57, 20, 105, 80], ⟨38, true, (49771/500000)⟩⟩, ⟨.polynomial 9, [99, 31, 58, 98, 38], ⟨138, true, (25689/200000)⟩⟩]
def state21 : List Endpoint := [⟨138, true, (25689/200000)⟩, ⟨38, true, (49771/500000)⟩, ⟨269, true, (18037/125000)⟩, ⟨126, true, (75689/500000)⟩, ⟨36, true, (106387/1000000)⟩, ⟨28, true, (22657/200000)⟩, ⟨569, true, (16023/50000)⟩, ⟨156, true, (313807/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [53, 8, 20, 101, 75], ⟨248, true, (131177/1000000)⟩⟩, ⟨.polynomial 10, [23, 94, 111, 58, 86], ⟨357, true, (2511/15625)⟩⟩, ⟨.polynomial 12, [112, 45, 23, 95, 87], ⟨578, true, (21341/125000)⟩⟩, ⟨.polynomial 13, [117, 61, 112, 23, 91], ⟨129, true, (101459/1000000)⟩⟩, ⟨.polynomial 14, [21, 98, 113, 104, 90], ⟨139, true, (61361/500000)⟩⟩, ⟨.polynomial 16, [6, 102, 26, 106, 92], ⟨358, true, (50967/500000)⟩⟩, ⟨.polynomial 17, [25, 100, 2, 102, 82], ⟨149, true, (24793/250000)⟩⟩, ⟨.polynomial 19, [107, 115, 14, 8, 106, 28, 90], ⟨356, true, (24573/125000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (24573/125000)⟩, ⟨149, true, (24793/250000)⟩, ⟨358, true, (50967/500000)⟩, ⟨139, true, (61361/500000)⟩, ⟨129, true, (101459/1000000)⟩, ⟨578, true, (21341/125000)⟩, ⟨357, true, (2511/15625)⟩, ⟨248, true, (131177/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨356, true, (24573/125000)⟩, ⟨149, true, (24793/250000)⟩, ⟨358, true, (50967/500000)⟩, ⟨139, true, (61361/500000)⟩, ⟨129, true, (101459/1000000)⟩, ⟨578, true, (21341/125000)⟩, ⟨357, true, (2511/15625)⟩, ⟨248, true, (131177/1000000)⟩, ⟨138, true, (25689/200000)⟩, ⟨38, true, (49771/500000)⟩, ⟨269, true, (18037/125000)⟩, ⟨126, true, (75689/500000)⟩, ⟨36, true, (106387/1000000)⟩, ⟨28, true, (22657/200000)⟩, ⟨569, true, (16023/50000)⟩, ⟨148, true, (10501/31250)⟩, ⟨146, true, (171629/500000)⟩, ⟨259, true, (184541/500000)⟩, ⟨237, true, (325479/1000000)⟩, ⟨235, true, (207507/500000)⟩, ⟨48, true, (351391/1000000)⟩, ⟨14, true, (84379/250000)⟩, ⟨37, true, (305061/1000000)⟩, ⟨25, true, (160593/500000)⟩, ⟨249, true, (701503/1000000)⟩, ⟨124, true, (361339/500000)⟩, ⟨58, true, (145157/200000)⟩, ⟨35, true, (44051/62500)⟩, ⟨367, true, (52483/500000)⟩, ⟨27, true, (67593/500000)⟩, ⟨127, true, (209471/1000000)⟩, ⟨167, true, (30707/250000)⟩, ⟨17, true, (37879/250000)⟩, ⟨378, true, (10477/100000)⟩, ⟨368, true, (24123/250000)⟩, ⟨16, true, (17703/125000)⟩, ⟨679, true, (101653/1000000)⟩, ⟨678, true, (25187/200000)⟩, ⟨168, false, (98651/250000)⟩, ⟨179, true, (19203/200000)⟩, ⟨247, true, (31343/100000)⟩, ⟨245, true, (377753/1000000)⟩, ⟨56, true, (69953/250000)⟩, ⟨234, true, (17769/125000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 40, 42, 43, 44, 46, 53, 56, 57, 58, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [39, 43, 73, 25, 3, 40, 53], ⟨137, true, (17017/125000)⟩⟩, ⟨.polynomial 69, [13, 80, 29, 24, 23, 81, 58], ⟨67, true, (9559/100000)⟩⟩, ⟨.polynomial 23, [44, 10, 85, 77, 28, 76, 66], ⟨568, true, (57853/250000)⟩⟩, ⟨.polynomial 24, [44, 77, 83, 80, 84, 78, 59], ⟨456, true, (773/4000)⟩⟩, ⟨.polynomial 25, [85, 3, 82, 81, 44, 78, 60], ⟨467, true, (32171/250000)⟩⟩, ⟨.polynomial 76, [83, 6, 41, 30, 15, 75, 51], ⟨279, true, (154119/1000000)⟩⟩, ⟨.polynomial 70, [82, 17, 13, 80, 88, 22, 44], ⟨234, true, (147491/1000000)⟩⟩, ⟨.polynomial 71, [48, 46, 78, 37, 24, 77, 60], ⟨157, true, (102767/1000000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (102767/1000000)⟩, ⟨234, true, (147491/1000000)⟩, ⟨279, true, (154119/1000000)⟩, ⟨467, true, (32171/250000)⟩, ⟨456, true, (773/4000)⟩, ⟨568, true, (57853/250000)⟩, ⟨67, true, (9559/100000)⟩, ⟨137, true, (17017/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [98, 5, 27, 91, 31, 42, 73], ⟨268, true, (103947/1000000)⟩⟩, ⟨.polynomial 34, [21, 44, 83], ⟨13, true, (341011/1000000)⟩⟩, ⟨.polynomial 35, [22, 8, 38], ⟨37, true, (306943/1000000)⟩⟩, ⟨.polynomial 73, [96, 9, 79], ⟨56, true, (28159/100000)⟩⟩, ⟨.polynomial 74, [10, 95, 49], ⟨78, true, (12581/40000)⟩⟩, ⟨.polynomial 38, [94, 93, 9], ⟨245, true, (1517/4000)⟩⟩, ⟨.polynomial 39, [95, 92, 9], ⟨247, true, (78671/250000)⟩⟩, ⟨.polynomial 75, [94, 45, 7], ⟨125, true, (202619/500000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (202619/500000)⟩, ⟨247, true, (78671/250000)⟩, ⟨245, true, (1517/4000)⟩, ⟨78, true, (12581/40000)⟩, ⟨56, true, (28159/100000)⟩, ⟨37, true, (306943/1000000)⟩, ⟨13, true, (341011/1000000)⟩, ⟨268, true, (103947/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [94, 7, 53], ⟨278, true, (161441/500000)⟩⟩, ⟨.polynomial 42, [87, 12, 48], ⟨146, true, (5383/15625)⟩⟩, ⟨.polynomial 44, [10, 23, 85], ⟨158, true, (73299/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [85, 98, 104, 48, 32, 78], ⟨78, false, (305311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 20, 8, 32, 104, 23, 89], ⟨169, true, (25637/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 27, 106, 10, 105, 24, 90], ⟨179, true, (96153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 96, 57, 34, 42, 98, 37], ⟨468, true, (33717/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [87, 97, 58, 35, 49, 25, 4], ⟨568, true, (232487/1000000)⟩⟩]
def state25 : List Endpoint := [⟨568, true, (232487/1000000)⟩, ⟨468, true, (33717/200000)⟩, ⟨179, true, (96153/1000000)⟩, ⟨169, true, (25637/250000)⟩, ⟨78, false, (305311/500000)⟩, ⟨158, true, (73299/200000)⟩, ⟨146, true, (5383/15625)⟩, ⟨278, true, (161441/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 98, 59, 36, 11, 57, 91], ⟨678, true, (126741/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [85, 93, 23, 110, 45, 97, 2], ⟨478, true, (3817/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [86, 94, 24, 111, 52, 2], ⟨578, true, (171239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [86, 3, 110, 15, 54, 36], ⟨36, true, (106763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [87, 4, 111, 16, 93, 30], ⟨356, false, (117289/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [88, 5, 112, 17, 87, 10], ⟨168, false, (78459/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 5, 113, 28, 120, 48, 112], ⟨236, true, (128407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [87, 105, 42, 0, 14, 64, 98], ⟨678, true, (32023/250000)⟩⟩]
def state26 : List Endpoint := [⟨678, true, (32023/250000)⟩, ⟨236, true, (128407/1000000)⟩, ⟨168, false, (78459/200000)⟩, ⟨356, false, (117289/250000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨578, true, (171239/1000000)⟩, ⟨478, true, (3817/25000)⟩, ⟨678, true, (126741/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨678, true, (32023/250000)⟩, ⟨236, true, (128407/1000000)⟩, ⟨168, false, (78459/200000)⟩, ⟨356, false, (117289/250000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨578, true, (171239/1000000)⟩, ⟨478, true, (3817/25000)⟩, ⟨568, true, (232487/1000000)⟩, ⟨468, true, (33717/200000)⟩, ⟨179, true, (96153/1000000)⟩, ⟨169, true, (25637/250000)⟩, ⟨146, true, (5383/15625)⟩, ⟨125, true, (202619/500000)⟩, ⟨247, true, (78671/250000)⟩, ⟨245, true, (1517/4000)⟩, ⟨56, true, (28159/100000)⟩, ⟨13, true, (341011/1000000)⟩, ⟨157, true, (102767/1000000)⟩, ⟨234, true, (147491/1000000)⟩, ⟨279, true, (154119/1000000)⟩, ⟨467, true, (32171/250000)⟩, ⟨456, true, (773/4000)⟩, ⟨67, true, (9559/100000)⟩, ⟨356, true, (24573/125000)⟩, ⟨149, true, (24793/250000)⟩, ⟨358, true, (50967/500000)⟩, ⟨129, true, (101459/1000000)⟩, ⟨138, true, (25689/200000)⟩, ⟨38, true, (49771/500000)⟩, ⟨126, true, (75689/500000)⟩, ⟨569, true, (16023/50000)⟩, ⟨14, true, (84379/250000)⟩, ⟨25, true, (160593/500000)⟩, ⟨249, true, (701503/1000000)⟩, ⟨124, true, (361339/500000)⟩, ⟨367, true, (52483/500000)⟩, ⟨127, true, (209471/1000000)⟩, ⟨17, true, (37879/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 36, 40, 41, 43, 46, 53, 55, 56, 57, 60, 62, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 68, 29, 1, 19, 67, 9], ⟨679, true, (4089/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [39, 36, 73, 2, 84, 17, 38], ⟨16, true, (144831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 23, 76, 77, 36, 14], ⟨126, true, (152023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 14, 0, 78, 79, 73, 30], ⟨368, true, (2419/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [52, 68, 40, 17, 22, 75], ⟨347, true, (91059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [53, 69, 41, 18, 81, 75, 32], ⟨378, true, (4229/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 70, 42, 19, 39, 30], ⟨479, true, (110037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 0, 74, 2, 23, 38, 85], ⟨17, true, (153723/1000000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (153723/1000000)⟩, ⟨479, true, (110037/1000000)⟩, ⟨378, true, (4229/40000)⟩, ⟨347, true, (91059/500000)⟩, ⟨368, true, (2419/25000)⟩, ⟨126, true, (152023/1000000)⟩, ⟨16, true, (144831/1000000)⟩, ⟨679, true, (4089/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 1, 75, 3, 76, 19, 18], ⟨167, true, (247/2000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [49, 0, 29, 73, 74, 72, 39], ⟨579, true, (126923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [49, 9, 3, 30, 44, 7, 36], ⟨127, true, (105747/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [53, 2, 73, 28, 43, 94, 93], ⟨27, true, (34141/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 73, 17, 29, 35, 80, 8], ⟨367, true, (105257/1000000)⟩⟩, ⟨.polynomial 48, [0, 75], ⟨35, true, (705107/1000000)⟩⟩, ⟨.polynomial 49, [76, 14], ⟨58, true, (363971/500000)⟩⟩, ⟨.polynomial 50, [87, 6], ⟨124, true, (14467/20000)⟩⟩]
def state28 : List Endpoint := [⟨124, true, (14467/20000)⟩, ⟨58, true, (363971/500000)⟩, ⟨35, true, (705107/1000000)⟩, ⟨367, true, (105257/1000000)⟩, ⟨27, true, (34141/250000)⟩, ⟨127, true, (105747/500000)⟩, ⟨579, true, (126923/1000000)⟩, ⟨167, true, (247/2000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [88, 15], ⟨249, true, (28083/40000)⟩⟩, ⟨.polynomial 52, [5, 96, 90], ⟨25, true, (80641/250000)⟩⟩, ⟨.polynomial 53, [22, 16, 86], ⟨13, true, (172297/500000)⟩⟩, ⟨.polynomial 54, [23, 41, 6], ⟨37, true, (30761/100000)⟩⟩, ⟨.polynomial 55, [100, 12, 84], ⟨14, true, (339723/1000000)⟩⟩, ⟨.polynomial 56, [102, 98, 29], ⟨48, true, (70917/200000)⟩⟩, ⟨.polynomial 57, [23, 96, 45], ⟨235, true, (417991/1000000)⟩⟩, ⟨.polynomial 59, [24, 95, 10], ⟨237, true, (40833/125000)⟩⟩]
def state29 : List Endpoint := [⟨237, true, (40833/125000)⟩, ⟨235, true, (417991/1000000)⟩, ⟨48, true, (70917/200000)⟩, ⟨14, true, (339723/1000000)⟩, ⟨37, true, (30761/100000)⟩, ⟨13, true, (172297/500000)⟩, ⟨25, true, (80641/250000)⟩, ⟨249, true, (28083/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [97, 13, 41], ⟨125, true, (407261/1000000)⟩⟩, ⟨.polynomial 62, [98, 44, 15], ⟨259, true, (187021/500000)⟩⟩, ⟨.polynomial 63, [90, 46, 17], ⟨146, true, (10787/31250)⟩⟩, ⟨.polynomial 64, [91, 33, 88], ⟨148, true, (8467/25000)⟩⟩, ⟨.polynomial 65, [45, 90, 19], ⟨156, true, (319267/1000000)⟩⟩, ⟨.polynomial 66, [91, 19, 28], ⟨569, true, (80537/250000)⟩⟩, ⟨.polynomial 67, [114, 15, 12, 58, 89], ⟨28, true, (113871/1000000)⟩⟩, ⟨.polynomial 3, [17, 108, 59, 46, 84], ⟨36, true, (53397/500000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (53397/500000)⟩, ⟨28, true, (113871/1000000)⟩, ⟨569, true, (80537/250000)⟩, ⟨156, true, (319267/1000000)⟩, ⟨148, true, (8467/25000)⟩, ⟨146, true, (10787/31250)⟩, ⟨259, true, (187021/500000)⟩, ⟨125, true, (407261/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 5, [16, 106, 107, 7, 81], ⟨126, true, (76193/500000)⟩⟩, ⟨.polynomial 6, [108, 7, 16, 107, 82], ⟨269, true, (145041/1000000)⟩⟩, ⟨.polynomial 7, [118, 59, 20, 110, 85], ⟨38, true, (3987/40000)⟩⟩, ⟨.polynomial 9, [104, 31, 60, 103, 38], ⟨138, true, (129517/1000000)⟩⟩, ⟨.polynomial 68, [54, 8, 20, 106, 80], ⟨248, true, (133741/1000000)⟩⟩, ⟨.polynomial 10, [23, 99, 116, 60, 91], ⟨357, true, (20141/125000)⟩⟩, ⟨.polynomial 12, [117, 45, 23, 100, 92], ⟨578, true, (1373/8000)⟩⟩, ⟨.polynomial 13, [122, 63, 117, 23, 96], ⟨129, true, (101587/1000000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (101587/1000000)⟩, ⟨578, true, (1373/8000)⟩, ⟨357, true, (20141/125000)⟩, ⟨248, true, (133741/1000000)⟩, ⟨138, true, (129517/1000000)⟩, ⟨38, true, (3987/40000)⟩, ⟨269, true, (145041/1000000)⟩, ⟨126, true, (76193/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨129, true, (101587/1000000)⟩, ⟨578, true, (1373/8000)⟩, ⟨357, true, (20141/125000)⟩, ⟨248, true, (133741/1000000)⟩, ⟨138, true, (129517/1000000)⟩, ⟨38, true, (3987/40000)⟩, ⟨269, true, (145041/1000000)⟩, ⟨126, true, (76193/500000)⟩, ⟨36, true, (53397/500000)⟩, ⟨28, true, (113871/1000000)⟩, ⟨569, true, (80537/250000)⟩, ⟨156, true, (319267/1000000)⟩, ⟨148, true, (8467/25000)⟩, ⟨146, true, (10787/31250)⟩, ⟨259, true, (187021/500000)⟩, ⟨237, true, (40833/125000)⟩, ⟨235, true, (417991/1000000)⟩, ⟨48, true, (70917/200000)⟩, ⟨14, true, (339723/1000000)⟩, ⟨37, true, (30761/100000)⟩, ⟨13, true, (172297/500000)⟩, ⟨25, true, (80641/250000)⟩, ⟨249, true, (28083/40000)⟩, ⟨124, true, (14467/20000)⟩, ⟨58, true, (363971/500000)⟩, ⟨35, true, (705107/1000000)⟩, ⟨367, true, (105257/1000000)⟩, ⟨27, true, (34141/250000)⟩, ⟨127, true, (105747/500000)⟩, ⟨167, true, (247/2000)⟩, ⟨17, true, (153723/1000000)⟩, ⟨378, true, (4229/40000)⟩, ⟨368, true, (2419/25000)⟩, ⟨16, true, (144831/1000000)⟩, ⟨679, true, (4089/40000)⟩, ⟨678, true, (32023/250000)⟩, ⟨168, false, (78459/200000)⟩, ⟨179, true, (96153/1000000)⟩, ⟨247, true, (78671/250000)⟩, ⟨245, true, (1517/4000)⟩, ⟨56, true, (28159/100000)⟩, ⟨234, true, (147491/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 38, 39, 40, 42, 49, 53, 54, 55, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 14, [20, 67, 82, 73, 59], ⟨139, true, (123241/1000000)⟩⟩, ⟨.polynomial 16, [6, 71, 25, 75, 61], ⟨358, true, (102217/1000000)⟩⟩, ⟨.polynomial 17, [24, 69, 2, 71, 51], ⟨149, true, (49629/500000)⟩⟩, ⟨.polynomial 19, [76, 84, 14, 8, 75, 27, 59], ⟨356, true, (197629/1000000)⟩⟩, ⟨.polynomial 20, [41, 45, 75, 27, 3, 42, 55], ⟨137, true, (137177/1000000)⟩⟩, ⟨.polynomial 69, [13, 82, 31, 26, 24, 83, 60], ⟨67, true, (6017/62500)⟩⟩, ⟨.polynomial 23, [46, 10, 87, 79, 30, 78, 68], ⟨568, true, (232519/1000000)⟩⟩, ⟨.polynomial 24, [46, 79, 85, 82, 86, 80, 61], ⟨456, true, (193461/1000000)⟩⟩]
def state32 : List Endpoint := [⟨456, true, (193461/1000000)⟩, ⟨568, true, (232519/1000000)⟩, ⟨67, true, (6017/62500)⟩, ⟨137, true, (137177/1000000)⟩, ⟨356, true, (197629/1000000)⟩, ⟨149, true, (49629/500000)⟩, ⟨358, true, (102217/1000000)⟩, ⟨139, true, (123241/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 25, [87, 3, 84, 83, 46, 80, 62], ⟨467, true, (8063/62500)⟩⟩, ⟨.polynomial 76, [85, 6, 43, 32, 15, 77, 53], ⟨279, true, (19377/125000)⟩⟩, ⟨.polynomial 70, [84, 17, 13, 82, 90, 23, 46], ⟨234, true, (74831/500000)⟩⟩, ⟨.polynomial 71, [50, 48, 80, 39, 25, 79, 62], ⟨157, true, (25933/250000)⟩⟩, ⟨.polynomial 72, [100, 5, 28, 93, 33, 44, 75], ⟨268, true, (104631/1000000)⟩⟩, ⟨.polynomial 34, [21, 46, 85], ⟨13, true, (2757/8000)⟩⟩, ⟨.polynomial 35, [22, 8, 40], ⟨37, true, (308323/1000000)⟩⟩, ⟨.polynomial 73, [98, 9, 81], ⟨56, true, (8821/31250)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (8821/31250)⟩, ⟨37, true, (308323/1000000)⟩, ⟨13, true, (2757/8000)⟩, ⟨268, true, (104631/1000000)⟩, ⟨157, true, (25933/250000)⟩, ⟨234, true, (74831/500000)⟩, ⟨279, true, (19377/125000)⟩, ⟨467, true, (8063/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [95, 94, 8], ⟨245, true, (379461/1000000)⟩⟩, ⟨.polynomial 39, [96, 93, 8], ⟨247, true, (4922/15625)⟩⟩, ⟨.polynomial 75, [95, 46, 6], ⟨125, true, (204113/500000)⟩⟩, ⟨.polynomial 41, [95, 6, 54], ⟨278, true, (325723/1000000)⟩⟩, ⟨.polynomial 42, [88, 11, 49], ⟨146, true, (86377/250000)⟩⟩, ⟨.polynomial 44, [9, 22, 86], ⟨158, true, (368357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [86, 99, 105, 49, 31, 79], ⟨78, false, (305269/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 19, 7, 31, 105, 22, 90], ⟨169, true, (102739/1000000)⟩⟩]
def state34 : List Endpoint := [⟨169, true, (102739/1000000)⟩, ⟨78, false, (305269/500000)⟩, ⟨158, true, (368357/1000000)⟩, ⟨146, true, (86377/250000)⟩, ⟨278, true, (325723/1000000)⟩, ⟨125, true, (204113/500000)⟩, ⟨247, true, (4922/15625)⟩, ⟨245, true, (379461/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 26, 107, 9, 106, 23, 91], ⟨179, true, (6013/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [87, 97, 58, 33, 42, 99, 37], ⟨468, true, (84807/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [88, 98, 59, 34, 50, 24, 4], ⟨568, true, (233453/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [85, 93, 21, 110, 44, 97, 1], ⟨478, true, (76717/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [86, 94, 22, 111, 52, 1], ⟨578, true, (171797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [86, 2, 110, 13, 54, 34], ⟨36, true, (21383/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [87, 3, 111, 14, 93, 28], ⟨356, false, (29269/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [88, 4, 112, 15, 87, 9], ⟨168, false, (391511/1000000)⟩⟩]
def state35 : List Endpoint := [⟨168, false, (391511/1000000)⟩, ⟨356, false, (29269/62500)⟩, ⟨36, true, (21383/200000)⟩, ⟨578, true, (171797/1000000)⟩, ⟨478, true, (76717/500000)⟩, ⟨568, true, (233453/1000000)⟩, ⟨468, true, (84807/500000)⟩, ⟨179, true, (6013/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨168, false, (391511/1000000)⟩, ⟨356, false, (29269/62500)⟩, ⟨36, true, (21383/200000)⟩, ⟨578, true, (171797/1000000)⟩, ⟨478, true, (76717/500000)⟩, ⟨568, true, (233453/1000000)⟩, ⟨468, true, (84807/500000)⟩, ⟨179, true, (6013/62500)⟩, ⟨169, true, (102739/1000000)⟩, ⟨78, false, (305269/500000)⟩, ⟨146, true, (86377/250000)⟩, ⟨278, true, (325723/1000000)⟩, ⟨125, true, (204113/500000)⟩, ⟨247, true, (4922/15625)⟩, ⟨245, true, (379461/1000000)⟩, ⟨56, true, (8821/31250)⟩, ⟨13, true, (2757/8000)⟩, ⟨157, true, (25933/250000)⟩, ⟨234, true, (74831/500000)⟩, ⟨279, true, (19377/125000)⟩, ⟨467, true, (8063/62500)⟩, ⟨456, true, (193461/1000000)⟩, ⟨67, true, (6017/62500)⟩, ⟨356, true, (197629/1000000)⟩, ⟨149, true, (49629/500000)⟩, ⟨358, true, (102217/1000000)⟩, ⟨129, true, (101587/1000000)⟩, ⟨138, true, (129517/1000000)⟩, ⟨38, true, (3987/40000)⟩, ⟨126, true, (76193/500000)⟩, ⟨569, true, (80537/250000)⟩, ⟨237, true, (40833/125000)⟩, ⟨14, true, (339723/1000000)⟩, ⟨25, true, (80641/250000)⟩, ⟨249, true, (28083/40000)⟩, ⟨124, true, (14467/20000)⟩, ⟨367, true, (105257/1000000)⟩, ⟨127, true, (105747/500000)⟩, ⟨17, true, (153723/1000000)⟩, ⟨378, true, (4229/40000)⟩, ⟨678, true, (32023/250000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 26, 28, 29, 30, 32, 36, 37, 39, 42, 47, 50, 53, 54, 55, 58, 60, 62, 63, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 40, 80, 22, 87, 31, 79], ⟨236, true, (8037/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 72, 30, 0, 12, 40, 65], ⟨678, true, (128731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 73, 31, 1, 21, 72, 9], ⟨679, true, (102363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [44, 39, 78, 2, 89, 19, 41], ⟨16, true, (145901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [56, 25, 81, 82, 39, 16], ⟨126, true, (38129/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 15, 0, 83, 84, 78, 32], ⟨368, true, (48437/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 73, 43, 19, 24, 80], ⟨347, true, (182519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 74, 44, 20, 86, 80, 34], ⟨378, true, (26531/250000)⟩⟩]
def state36 : List Endpoint := [⟨378, true, (26531/250000)⟩, ⟨347, true, (182519/1000000)⟩, ⟨368, true, (48437/500000)⟩, ⟨126, true, (38129/250000)⟩, ⟨16, true, (145901/1000000)⟩, ⟨679, true, (102363/1000000)⟩, ⟨678, true, (128731/1000000)⟩, ⟨236, true, (8037/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 75, 45, 21, 42, 32], ⟨479, true, (55083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 0, 79, 2, 25, 41, 90], ⟨17, true, (77247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 1, 80, 3, 81, 20, 18], ⟨167, true, (123659/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [54, 0, 31, 78, 79, 77, 41], ⟨579, true, (5087/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [54, 9, 3, 32, 47, 7, 38], ⟨127, true, (105961/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [58, 2, 78, 30, 46, 99, 98], ⟨27, true, (136883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 78, 17, 31, 37, 85, 8], ⟨367, true, (21079/200000)⟩⟩, ⟨.polynomial 48, [0, 80], ⟨35, true, (141049/200000)⟩⟩]
def state37 : List Endpoint := [⟨35, true, (141049/200000)⟩, ⟨367, true, (21079/200000)⟩, ⟨27, true, (136883/1000000)⟩, ⟨127, true, (105961/500000)⟩, ⟨579, true, (5087/40000)⟩, ⟨167, true, (123659/1000000)⟩, ⟨17, true, (77247/500000)⟩, ⟨479, true, (55083/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [81, 14], ⟨58, true, (728581/1000000)⟩⟩, ⟨.polynomial 50, [92, 6], ⟨124, true, (723509/1000000)⟩⟩, ⟨.polynomial 51, [93, 15], ⟨249, true, (702213/1000000)⟩⟩, ⟨.polynomial 52, [5, 101, 95], ⟨25, true, (322883/1000000)⟩⟩, ⟨.polynomial 53, [22, 16, 91], ⟨13, true, (43227/125000)⟩⟩, ⟨.polynomial 55, [104, 11, 88], ⟨14, true, (170247/500000)⟩⟩, ⟨.polynomial 56, [106, 102, 28], ⟨48, true, (177807/500000)⟩⟩, ⟨.polynomial 77, [45, 103, 21], ⟨78, true, (318003/1000000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (318003/1000000)⟩, ⟨48, true, (177807/500000)⟩, ⟨14, true, (170247/500000)⟩, ⟨13, true, (43227/125000)⟩, ⟨25, true, (322883/1000000)⟩, ⟨249, true, (702213/1000000)⟩, ⟨124, true, (723509/1000000)⟩, ⟨58, true, (728581/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [23, 101, 47], ⟨235, true, (419221/1000000)⟩⟩, ⟨.polynomial 59, [24, 100, 10], ⟨237, true, (326987/1000000)⟩⟩, ⟨.polynomial 61, [102, 13, 43], ⟨125, true, (204327/500000)⟩⟩, ⟨.polynomial 62, [103, 46, 15], ⟨259, true, (375191/1000000)⟩⟩, ⟨.polynomial 63, [95, 48, 17], ⟨146, true, (345667/1000000)⟩⟩, ⟨.polynomial 64, [96, 33, 93], ⟨148, true, (169717/500000)⟩⟩, ⟨.polynomial 65, [47, 95, 19], ⟨156, true, (320391/1000000)⟩⟩, ⟨.polynomial 66, [96, 19, 28], ⟨569, true, (161269/500000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (161269/500000)⟩, ⟨156, true, (320391/1000000)⟩, ⟨148, true, (169717/500000)⟩, ⟨146, true, (345667/1000000)⟩, ⟨259, true, (375191/1000000)⟩, ⟨125, true, (204327/500000)⟩, ⟨237, true, (326987/1000000)⟩, ⟨235, true, (419221/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨569, true, (161269/500000)⟩, ⟨156, true, (320391/1000000)⟩, ⟨148, true, (169717/500000)⟩, ⟨146, true, (345667/1000000)⟩, ⟨259, true, (375191/1000000)⟩, ⟨125, true, (204327/500000)⟩, ⟨237, true, (326987/1000000)⟩, ⟨235, true, (419221/1000000)⟩, ⟨78, true, (318003/1000000)⟩, ⟨48, true, (177807/500000)⟩, ⟨14, true, (170247/500000)⟩, ⟨13, true, (43227/125000)⟩, ⟨25, true, (322883/1000000)⟩, ⟨249, true, (702213/1000000)⟩, ⟨124, true, (723509/1000000)⟩, ⟨58, true, (728581/1000000)⟩, ⟨35, true, (141049/200000)⟩, ⟨367, true, (21079/200000)⟩, ⟨27, true, (136883/1000000)⟩, ⟨127, true, (105961/500000)⟩, ⟨167, true, (123659/1000000)⟩, ⟨17, true, (77247/500000)⟩, ⟨378, true, (26531/250000)⟩, ⟨368, true, (48437/500000)⟩, ⟨16, true, (145901/1000000)⟩, ⟨679, true, (102363/1000000)⟩, ⟨678, true, (128731/1000000)⟩, ⟨168, false, (391511/1000000)⟩, ⟨356, false, (29269/62500)⟩, ⟨568, true, (233453/1000000)⟩, ⟨179, true, (6013/62500)⟩, ⟨247, true, (4922/15625)⟩, ⟨245, true, (379461/1000000)⟩, ⟨56, true, (8821/31250)⟩, ⟨234, true, (74831/500000)⟩, ⟨356, true, (197629/1000000)⟩, ⟨149, true, (49629/500000)⟩, ⟨358, true, (102217/1000000)⟩, ⟨38, true, (3987/40000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 29, 30, 32, 33, 37, 39, 45, 46, 47, 50, 55, 56, 57, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [85, 15, 12, 38, 60], ⟨28, true, (14253/125000)⟩⟩, ⟨.polynomial 3, [17, 79, 39, 34, 55], ⟨36, true, (106929/1000000)⟩⟩, ⟨.polynomial 5, [16, 77, 78, 7, 52], ⟨126, true, (30519/200000)⟩⟩, ⟨.polynomial 6, [79, 7, 16, 78, 53], ⟨269, true, (29043/200000)⟩⟩, ⟨.polynomial 7, [89, 41, 20, 81, 56], ⟨38, true, (99727/1000000)⟩⟩, ⟨.polynomial 9, [75, 28, 42, 74, 33], ⟨138, true, (64969/500000)⟩⟩, ⟨.polynomial 68, [40, 8, 20, 77, 51], ⟨248, true, (67363/500000)⟩⟩, ⟨.polynomial 10, [23, 70, 87, 42, 62], ⟨357, true, (8067/50000)⟩⟩]
def state40 : List Endpoint := [⟨357, true, (8067/50000)⟩, ⟨248, true, (67363/500000)⟩, ⟨138, true, (64969/500000)⟩, ⟨38, true, (99727/1000000)⟩, ⟨269, true, (29043/200000)⟩, ⟨126, true, (30519/200000)⟩, ⟨36, true, (106929/1000000)⟩, ⟨28, true, (14253/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 12, [88, 37, 23, 71, 63], ⟨578, true, (171911/1000000)⟩⟩, ⟨.polynomial 13, [93, 45, 88, 23, 67], ⟨129, true, (50809/500000)⟩⟩, ⟨.polynomial 14, [21, 74, 89, 80, 66], ⟨139, true, (61707/500000)⟩⟩, ⟨.polynomial 16, [6, 78, 26, 82, 68], ⟨358, true, (51151/500000)⟩⟩, ⟨.polynomial 17, [25, 76, 2, 78, 58], ⟨149, true, (99279/1000000)⟩⟩, ⟨.polynomial 19, [83, 91, 14, 8, 82, 28, 66], ⟨356, true, (197879/1000000)⟩⟩, ⟨.polynomial 20, [44, 48, 82, 28, 3, 45, 62], ⟨137, true, (137549/1000000)⟩⟩, ⟨.polynomial 78, [41, 27, 23, 90, 93, 89, 62], ⟨67, true, (96523/1000000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (96523/1000000)⟩, ⟨137, true, (137549/1000000)⟩, ⟨356, true, (197879/1000000)⟩, ⟨149, true, (99279/1000000)⟩, ⟨358, true, (51151/500000)⟩, ⟨139, true, (61707/500000)⟩, ⟨129, true, (50809/500000)⟩, ⟨578, true, (171911/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 24, [48, 85, 91, 88, 92, 86, 67], ⟨456, true, (19349/100000)⟩⟩, ⟨.polynomial 25, [93, 2, 90, 89, 48, 86, 68], ⟨467, true, (64553/500000)⟩⟩, ⟨.polynomial 76, [91, 5, 43, 32, 14, 83, 59], ⟨279, true, (155231/1000000)⟩⟩, ⟨.polynomial 70, [90, 16, 12, 88, 96, 22, 46], ⟨234, true, (3759/25000)⟩⟩, ⟨.polynomial 71, [52, 50, 86, 39, 24, 85, 68], ⟨157, true, (51973/500000)⟩⟩, ⟨.polynomial 72, [106, 50, 28, 99, 33, 44, 81], ⟨268, true, (52469/500000)⟩⟩, ⟨.polynomial 34, [20, 46, 91], ⟨13, true, (34583/100000)⟩⟩, ⟨.polynomial 35, [21, 7, 40], ⟨37, true, (308847/1000000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (308847/1000000)⟩, ⟨13, true, (34583/100000)⟩, ⟨268, true, (52469/500000)⟩, ⟨157, true, (51973/500000)⟩, ⟨234, true, (3759/25000)⟩, ⟨279, true, (155231/1000000)⟩, ⟨467, true, (64553/500000)⟩, ⟨456, true, (19349/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 73, [104, 8, 87], ⟨56, true, (282523/1000000)⟩⟩, ⟨.polynomial 38, [101, 100, 8], ⟨245, true, (37949/100000)⟩⟩, ⟨.polynomial 39, [102, 99, 8], ⟨247, true, (157553/500000)⟩⟩, ⟨.polynomial 75, [101, 46, 6], ⟨125, true, (102217/250000)⟩⟩, ⟨.polynomial 41, [101, 6, 54], ⟨278, true, (326669/1000000)⟩⟩, ⟨.polynomial 42, [94, 11, 49], ⟨146, true, (69153/200000)⟩⟩, ⟨.polynomial 44, [9, 21, 92], ⟨158, true, (368857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [92, 105, 111, 49, 30, 85], ⟨78, false, (152629/250000)⟩⟩]
def state43 : List Endpoint := [⟨78, false, (152629/250000)⟩, ⟨158, true, (368857/1000000)⟩, ⟨146, true, (69153/200000)⟩, ⟨278, true, (326669/1000000)⟩, ⟨125, true, (102217/250000)⟩, ⟨247, true, (157553/500000)⟩, ⟨245, true, (37949/100000)⟩, ⟨56, true, (282523/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 18, 7, 30, 111, 21, 96], ⟨169, true, (102803/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [93, 25, 113, 9, 112, 22, 97], ⟨179, true, (96227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [93, 103, 58, 32, 43, 105, 36], ⟨468, true, (169931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [94, 104, 59, 33, 50, 23, 4], ⟨568, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [91, 99, 20, 116, 45, 103, 1], ⟨478, true, (6147/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [92, 100, 21, 117, 52, 1], ⟨578, true, (85981/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [92, 2, 116, 13, 54, 33], ⟨36, true, (4279/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [93, 3, 117, 14, 99, 27], ⟨356, false, (116999/250000)⟩⟩]
def state44 : List Endpoint := [⟨356, false, (116999/250000)⟩, ⟨36, true, (4279/40000)⟩, ⟨578, true, (85981/500000)⟩, ⟨478, true, (6147/40000)⟩, ⟨568, true, (116869/500000)⟩, ⟨468, true, (169931/1000000)⟩, ⟨179, true, (96227/1000000)⟩, ⟨169, true, (102803/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨356, false, (116999/250000)⟩, ⟨36, true, (4279/40000)⟩, ⟨578, true, (85981/500000)⟩, ⟨478, true, (6147/40000)⟩, ⟨568, true, (116869/500000)⟩, ⟨468, true, (169931/1000000)⟩, ⟨179, true, (96227/1000000)⟩, ⟨169, true, (102803/1000000)⟩, ⟨78, false, (152629/250000)⟩, ⟨158, true, (368857/1000000)⟩, ⟨146, true, (69153/200000)⟩, ⟨278, true, (326669/1000000)⟩, ⟨125, true, (102217/250000)⟩, ⟨247, true, (157553/500000)⟩, ⟨245, true, (37949/100000)⟩, ⟨56, true, (282523/1000000)⟩, ⟨13, true, (34583/100000)⟩, ⟨157, true, (51973/500000)⟩, ⟨234, true, (3759/25000)⟩, ⟨279, true, (155231/1000000)⟩, ⟨467, true, (64553/500000)⟩, ⟨456, true, (19349/100000)⟩, ⟨67, true, (96523/1000000)⟩, ⟨356, true, (197879/1000000)⟩, ⟨149, true, (99279/1000000)⟩, ⟨358, true, (51151/500000)⟩, ⟨129, true, (50809/500000)⟩, ⟨138, true, (64969/500000)⟩, ⟨38, true, (99727/1000000)⟩, ⟨126, true, (30519/200000)⟩, ⟨569, true, (161269/500000)⟩, ⟨237, true, (326987/1000000)⟩, ⟨14, true, (170247/500000)⟩, ⟨25, true, (322883/1000000)⟩, ⟨249, true, (702213/1000000)⟩, ⟨124, true, (723509/1000000)⟩, ⟨367, true, (21079/200000)⟩, ⟨127, true, (105961/500000)⟩, ⟨17, true, (77247/500000)⟩, ⟨378, true, (26531/250000)⟩, ⟨678, true, (128731/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 34, 35, 37, 40, 46, 50, 52, 53, 54, 57, 59, 61, 62, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [56, 4, 80, 15, 55, 9], ⟨168, false, (391243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 41, 81, 23, 88, 32, 80], ⟨236, true, (128643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 73, 31, 0, 13, 41, 66], ⟨678, true, (403/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 74, 32, 1, 22, 73, 9], ⟨679, true, (51199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [45, 40, 79, 2, 90, 20, 42], ⟨16, true, (18283/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 26, 82, 83, 40, 17], ⟨126, true, (9539/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 16, 0, 84, 85, 79, 33], ⟨368, true, (96919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 74, 44, 20, 25, 81], ⟨347, true, (36529/200000)⟩⟩]
def state45 : List Endpoint := [⟨347, true, (36529/200000)⟩, ⟨368, true, (96919/1000000)⟩, ⟨126, true, (9539/62500)⟩, ⟨16, true, (18283/125000)⟩, ⟨679, true, (51199/500000)⟩, ⟨678, true, (403/3125)⟩, ⟨236, true, (128643/1000000)⟩, ⟨168, false, (391243/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 75, 45, 21, 87, 81, 35], ⟨378, true, (106279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 76, 46, 22, 43, 33], ⟨479, true, (110199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 0, 80, 2, 26, 42, 91], ⟨17, true, (154753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 1, 81, 3, 82, 21, 18], ⟨167, true, (15463/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 0, 32, 79, 80, 78, 42], ⟨579, true, (127233/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 9, 3, 33, 48, 7, 39], ⟨127, true, (8481/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [59, 2, 79, 31, 47, 100, 99], ⟨27, true, (428/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 79, 17, 32, 38, 86, 8], ⟨367, true, (10543/100000)⟩⟩]
def state46 : List Endpoint := [⟨367, true, (10543/100000)⟩, ⟨27, true, (428/3125)⟩, ⟨127, true, (8481/40000)⟩, ⟨579, true, (127233/1000000)⟩, ⟨167, true, (15463/125000)⟩, ⟨17, true, (154753/1000000)⟩, ⟨479, true, (110199/1000000)⟩, ⟨378, true, (106279/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [0, 81], ⟨35, true, (2204/3125)⟩⟩, ⟨.polynomial 49, [82, 14], ⟨58, true, (72881/100000)⟩⟩, ⟨.polynomial 50, [93, 6], ⟨124, true, (361777/500000)⟩⟩, ⟨.polynomial 51, [94, 15], ⟨249, true, (87781/125000)⟩⟩, ⟨.polynomial 52, [5, 102, 96], ⟨25, true, (4037/12500)⟩⟩, ⟨.polynomial 53, [22, 16, 92], ⟨13, true, (346239/1000000)⟩⟩, ⟨.polynomial 55, [105, 11, 89], ⟨14, true, (340753/1000000)⟩⟩, ⟨.polynomial 56, [107, 103, 28], ⟨48, true, (355931/1000000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (355931/1000000)⟩, ⟨14, true, (340753/1000000)⟩, ⟨13, true, (346239/1000000)⟩, ⟨25, true, (4037/12500)⟩, ⟨249, true, (87781/125000)⟩, ⟨124, true, (361777/500000)⟩, ⟨58, true, (72881/100000)⟩, ⟨35, true, (2204/3125)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 77, [46, 104, 21], ⟨78, true, (318483/1000000)⟩⟩, ⟨.polynomial 57, [23, 102, 48], ⟨235, true, (209761/500000)⟩⟩, ⟨.polynomial 59, [24, 101, 10], ⟨237, true, (327073/1000000)⟩⟩, ⟨.polynomial 61, [103, 13, 44], ⟨125, true, (408971/1000000)⟩⟩, ⟨.polynomial 62, [104, 47, 15], ⟨259, true, (46933/125000)⟩⟩, ⟨.polynomial 63, [96, 49, 17], ⟨146, true, (34581/100000)⟩⟩, ⟨.polynomial 64, [97, 33, 94], ⟨148, true, (13587/40000)⟩⟩, ⟨.polynomial 65, [48, 96, 19], ⟨156, true, (6413/20000)⟩⟩]
def state48 : List Endpoint := [⟨156, true, (6413/20000)⟩, ⟨148, true, (13587/40000)⟩, ⟨146, true, (34581/100000)⟩, ⟨259, true, (46933/125000)⟩, ⟨125, true, (408971/1000000)⟩, ⟨237, true, (327073/1000000)⟩, ⟨235, true, (209761/500000)⟩, ⟨78, true, (318483/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨156, true, (6413/20000)⟩, ⟨148, true, (13587/40000)⟩, ⟨146, true, (34581/100000)⟩, ⟨259, true, (46933/125000)⟩, ⟨125, true, (408971/1000000)⟩, ⟨237, true, (327073/1000000)⟩, ⟨235, true, (209761/500000)⟩, ⟨78, true, (318483/1000000)⟩, ⟨48, true, (355931/1000000)⟩, ⟨14, true, (340753/1000000)⟩, ⟨13, true, (346239/1000000)⟩, ⟨25, true, (4037/12500)⟩, ⟨249, true, (87781/125000)⟩, ⟨124, true, (361777/500000)⟩, ⟨58, true, (72881/100000)⟩, ⟨35, true, (2204/3125)⟩, ⟨367, true, (10543/100000)⟩, ⟨27, true, (428/3125)⟩, ⟨127, true, (8481/40000)⟩, ⟨579, true, (127233/1000000)⟩, ⟨167, true, (15463/125000)⟩, ⟨17, true, (154753/1000000)⟩, ⟨378, true, (106279/1000000)⟩, ⟨368, true, (96919/1000000)⟩, ⟨16, true, (18283/125000)⟩, ⟨679, true, (51199/500000)⟩, ⟨678, true, (403/3125)⟩, ⟨168, false, (391243/1000000)⟩, ⟨356, false, (116999/250000)⟩, ⟨568, true, (116869/500000)⟩, ⟨179, true, (96227/1000000)⟩, ⟨247, true, (157553/500000)⟩, ⟨245, true, (37949/100000)⟩, ⟨56, true, (282523/1000000)⟩, ⟨234, true, (3759/25000)⟩, ⟨356, true, (197879/1000000)⟩, ⟨149, true, (99279/1000000)⟩, ⟨358, true, (51151/500000)⟩, ⟨38, true, (99727/1000000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 31, 32, 36, 38, 45, 46, 47, 50, 55, 56, 57, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [63, 19, 25], ⟨569, true, (322631/1000000)⟩⟩, ⟨.polynomial 67, [86, 15, 12, 39, 61], ⟨28, true, (28519/250000)⟩⟩, ⟨.polynomial 3, [17, 80, 40, 35, 56], ⟨36, true, (53489/500000)⟩⟩, ⟨.polynomial 5, [16, 78, 79, 7, 53], ⟨126, true, (38161/250000)⟩⟩, ⟨.polynomial 6, [80, 7, 16, 79, 54], ⟨269, true, (18157/125000)⟩⟩, ⟨.polynomial 7, [90, 42, 20, 82, 57], ⟨38, true, (49871/500000)⟩⟩, ⟨.polynomial 9, [76, 29, 43, 75, 34], ⟨138, true, (130091/1000000)⟩⟩, ⟨.polynomial 68, [41, 8, 20, 78, 52], ⟨248, true, (67521/500000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (67521/500000)⟩, ⟨138, true, (130091/1000000)⟩, ⟨38, true, (49871/500000)⟩, ⟨269, true, (18157/125000)⟩, ⟨126, true, (38161/250000)⟩, ⟨36, true, (53489/500000)⟩, ⟨28, true, (28519/250000)⟩, ⟨569, true, (322631/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [23, 71, 88, 43, 63], ⟨357, true, (161391/1000000)⟩⟩, ⟨.polynomial 12, [89, 38, 23, 72, 64], ⟨578, true, (172003/1000000)⟩⟩, ⟨.polynomial 13, [94, 46, 89, 23, 68], ⟨129, true, (50813/500000)⟩⟩, ⟨.polynomial 14, [21, 75, 90, 81, 67], ⟨139, true, (123473/1000000)⟩⟩, ⟨.polynomial 16, [6, 79, 26, 83, 69], ⟨358, true, (25583/250000)⟩⟩, ⟨.polynomial 17, [25, 77, 2, 79, 59], ⟨149, true, (24821/250000)⟩⟩, ⟨.polynomial 19, [84, 92, 14, 8, 83, 28, 67], ⟨356, true, (49487/250000)⟩⟩, ⟨.polynomial 20, [45, 49, 83, 28, 3, 46, 63], ⟨137, true, (137669/1000000)⟩⟩]
def state50 : List Endpoint := [⟨137, true, (137669/1000000)⟩, ⟨356, true, (49487/250000)⟩, ⟨149, true, (24821/250000)⟩, ⟨358, true, (25583/250000)⟩, ⟨139, true, (123473/1000000)⟩, ⟨129, true, (50813/500000)⟩, ⟨578, true, (172003/1000000)⟩, ⟨357, true, (161391/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [42, 27, 23, 91, 94, 90, 63], ⟨67, true, (48339/500000)⟩⟩, ⟨.polynomial 24, [49, 86, 92, 89, 93, 87, 68], ⟨456, true, (38699/200000)⟩⟩, ⟨.polynomial 25, [94, 2, 91, 90, 49, 87, 69], ⟨467, true, (129137/1000000)⟩⟩, ⟨.polynomial 76, [92, 5, 44, 32, 14, 84, 60], ⟨279, true, (77643/500000)⟩⟩, ⟨.polynomial 70, [91, 16, 12, 89, 97, 22, 47], ⟨234, true, (18823/125000)⟩⟩, ⟨.polynomial 71, [53, 51, 87, 39, 24, 86, 69], ⟨157, true, (51999/500000)⟩⟩, ⟨.polynomial 72, [107, 51, 28, 100, 33, 45, 82], ⟨268, true, (4201/40000)⟩⟩, ⟨.polynomial 34, [20, 47, 92], ⟨13, true, (173121/500000)⟩⟩]
def state51 : List Endpoint := [⟨13, true, (173121/500000)⟩, ⟨268, true, (4201/40000)⟩, ⟨157, true, (51999/500000)⟩, ⟨234, true, (18823/125000)⟩, ⟨279, true, (77643/500000)⟩, ⟨467, true, (129137/1000000)⟩, ⟨456, true, (38699/200000)⟩, ⟨67, true, (48339/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 35, [21, 7, 40], ⟨37, true, (154543/500000)⟩⟩, ⟨.polynomial 73, [105, 8, 88], ⟨56, true, (141339/500000)⟩⟩, ⟨.polynomial 38, [102, 101, 8], ⟨245, true, (75899/200000)⟩⟩, ⟨.polynomial 39, [103, 100, 8], ⟨247, true, (315137/1000000)⟩⟩, ⟨.polynomial 75, [102, 46, 6], ⟨125, true, (409023/1000000)⟩⟩, ⟨.polynomial 41, [102, 6, 55], ⟨278, true, (65397/200000)⟩⟩, ⟨.polynomial 42, [95, 11, 50], ⟨146, true, (345841/1000000)⟩⟩, ⟨.polynomial 44, [9, 21, 93], ⟨158, true, (369001/1000000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (369001/1000000)⟩, ⟨146, true, (345841/1000000)⟩, ⟨278, true, (65397/200000)⟩, ⟨125, true, (409023/1000000)⟩, ⟨247, true, (315137/1000000)⟩, ⟨245, true, (75899/200000)⟩, ⟨56, true, (141339/500000)⟩, ⟨37, true, (154543/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [93, 106, 112, 49, 30, 86], ⟨78, false, (610509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 18, 7, 30, 112, 21, 97], ⟨169, true, (102827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 25, 114, 9, 113, 22, 98], ⟨179, true, (96233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [94, 104, 59, 32, 43, 106, 36], ⟨468, true, (170033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [95, 105, 60, 33, 50, 23, 4], ⟨568, true, (116917/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [92, 100, 20, 117, 45, 104, 1], ⟨478, true, (123/800)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [93, 101, 21, 118, 52, 1], ⟨578, true, (8601/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [93, 2, 117, 13, 54, 33], ⟨36, true, (107001/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (107001/1000000)⟩, ⟨578, true, (8601/50000)⟩, ⟨478, true, (123/800)⟩, ⟨568, true, (116917/500000)⟩, ⟨468, true, (170033/1000000)⟩, ⟨179, true, (96233/1000000)⟩, ⟨169, true, (102827/1000000)⟩, ⟨78, false, (610509/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨36, true, (107001/1000000)⟩, ⟨578, true, (8601/50000)⟩, ⟨478, true, (123/800)⟩, ⟨568, true, (116917/500000)⟩, ⟨468, true, (170033/1000000)⟩, ⟨179, true, (96233/1000000)⟩, ⟨169, true, (102827/1000000)⟩, ⟨78, false, (610509/1000000)⟩, ⟨158, true, (369001/1000000)⟩, ⟨146, true, (345841/1000000)⟩, ⟨278, true, (65397/200000)⟩, ⟨125, true, (409023/1000000)⟩, ⟨247, true, (315137/1000000)⟩, ⟨245, true, (75899/200000)⟩, ⟨56, true, (141339/500000)⟩, ⟨13, true, (173121/500000)⟩, ⟨157, true, (51999/500000)⟩, ⟨234, true, (18823/125000)⟩, ⟨279, true, (77643/500000)⟩, ⟨467, true, (129137/1000000)⟩, ⟨456, true, (38699/200000)⟩, ⟨67, true, (48339/500000)⟩, ⟨356, true, (49487/250000)⟩, ⟨149, true, (24821/250000)⟩, ⟨358, true, (25583/250000)⟩, ⟨129, true, (50813/500000)⟩, ⟨138, true, (130091/1000000)⟩, ⟨38, true, (49871/500000)⟩, ⟨126, true, (38161/250000)⟩, ⟨569, true, (322631/1000000)⟩, ⟨237, true, (327073/1000000)⟩, ⟨14, true, (340753/1000000)⟩, ⟨25, true, (4037/12500)⟩, ⟨249, true, (87781/125000)⟩, ⟨124, true, (361777/500000)⟩, ⟨367, true, (10543/100000)⟩, ⟨127, true, (8481/40000)⟩, ⟨17, true, (154753/1000000)⟩, ⟨378, true, (106279/1000000)⟩, ⟨678, true, (403/3125)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 33, 34, 36, 39, 45, 49, 51, 52, 53, 56, 58, 61, 62, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [55, 3, 79, 14, 61, 24], ⟨356, false, (467813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [56, 4, 80, 15, 55, 9], ⟨168, false, (195547/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 41, 81, 23, 88, 32, 80], ⟨236, true, (8041/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 73, 31, 0, 13, 41, 66], ⟨678, true, (64521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 74, 32, 1, 22, 73, 9], ⟨679, true, (102407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [45, 40, 79, 2, 90, 20, 42], ⟨16, true, (146387/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 26, 82, 83, 40, 17], ⟨126, true, (152651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 16, 0, 84, 85, 79, 33], ⟨368, true, (19387/200000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (19387/200000)⟩, ⟨126, true, (152651/1000000)⟩, ⟨16, true, (146387/1000000)⟩, ⟨679, true, (102407/1000000)⟩, ⟨678, true, (64521/500000)⟩, ⟨236, true, (8041/62500)⟩, ⟨168, false, (195547/500000)⟩, ⟨356, false, (467813/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [58, 74, 44, 20, 25, 81], ⟨347, true, (36537/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 75, 45, 21, 87, 81, 35], ⟨378, true, (21267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 76, 46, 22, 43, 33], ⟨479, true, (1722/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 0, 80, 2, 26, 42, 91], ⟨17, true, (3871/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 1, 81, 3, 82, 21, 18], ⟨167, true, (123719/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [55, 0, 32, 79, 80, 78, 42], ⟨579, true, (127247/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [55, 9, 3, 33, 48, 7, 39], ⟨127, true, (53013/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [59, 2, 79, 31, 47, 100, 99], ⟨27, true, (6849/50000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (6849/50000)⟩, ⟨127, true, (53013/250000)⟩, ⟨579, true, (127247/1000000)⟩, ⟨167, true, (123719/1000000)⟩, ⟨17, true, (3871/25000)⟩, ⟨479, true, (1722/15625)⟩, ⟨378, true, (21267/200000)⟩, ⟨347, true, (36537/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 79, 17, 32, 38, 86, 8], ⟨367, true, (105441/1000000)⟩⟩, ⟨.polynomial 48, [0, 81], ⟨35, true, (705291/1000000)⟩⟩, ⟨.polynomial 49, [82, 14], ⟨58, true, (182223/250000)⟩⟩, ⟨.polynomial 50, [93, 6], ⟨124, true, (723569/1000000)⟩⟩, ⟨.polynomial 51, [94, 15], ⟨249, true, (702257/1000000)⟩⟩, ⟨.polynomial 52, [5, 102, 96], ⟨25, true, (16149/50000)⟩⟩, ⟨.polynomial 53, [22, 16, 92], ⟨13, true, (86597/250000)⟩⟩, ⟨.polynomial 55, [105, 11, 89], ⟨14, true, (8521/25000)⟩⟩]
def state56 : List Endpoint := [⟨14, true, (8521/25000)⟩, ⟨13, true, (86597/250000)⟩, ⟨25, true, (16149/50000)⟩, ⟨249, true, (702257/1000000)⟩, ⟨124, true, (723569/1000000)⟩, ⟨58, true, (182223/250000)⟩, ⟨35, true, (705291/1000000)⟩, ⟨367, true, (105441/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [107, 103, 28], ⟨48, true, (356033/1000000)⟩⟩, ⟨.polynomial 77, [46, 104, 21], ⟨78, true, (996/3125)⟩⟩, ⟨.polynomial 57, [23, 102, 48], ⟨235, true, (104901/250000)⟩⟩, ⟨.polynomial 59, [24, 101, 10], ⟨237, true, (327097/1000000)⟩⟩, ⟨.polynomial 61, [103, 13, 44], ⟨125, true, (8181/20000)⟩⟩, ⟨.polynomial 62, [104, 47, 15], ⟨259, true, (375533/1000000)⟩⟩, ⟨.polynomial 63, [96, 49, 17], ⟨146, true, (5404/15625)⟩⟩, ⟨.polynomial 64, [97, 33, 94], ⟨148, true, (1359/4000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (1359/4000)⟩, ⟨146, true, (5404/15625)⟩, ⟨259, true, (375533/1000000)⟩, ⟨125, true, (8181/20000)⟩, ⟨237, true, (327097/1000000)⟩, ⟨235, true, (104901/250000)⟩, ⟨78, true, (996/3125)⟩, ⟨48, true, (356033/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨148, true, (1359/4000)⟩, ⟨146, true, (5404/15625)⟩, ⟨259, true, (375533/1000000)⟩, ⟨125, true, (8181/20000)⟩, ⟨237, true, (327097/1000000)⟩, ⟨235, true, (104901/250000)⟩, ⟨78, true, (996/3125)⟩, ⟨48, true, (356033/1000000)⟩, ⟨14, true, (8521/25000)⟩, ⟨13, true, (86597/250000)⟩, ⟨25, true, (16149/50000)⟩, ⟨249, true, (702257/1000000)⟩, ⟨124, true, (723569/1000000)⟩, ⟨58, true, (182223/250000)⟩, ⟨35, true, (705291/1000000)⟩, ⟨367, true, (105441/1000000)⟩, ⟨27, true, (6849/50000)⟩, ⟨127, true, (53013/250000)⟩, ⟨579, true, (127247/1000000)⟩, ⟨167, true, (123719/1000000)⟩, ⟨17, true, (3871/25000)⟩, ⟨378, true, (21267/200000)⟩, ⟨368, true, (19387/200000)⟩, ⟨16, true, (146387/1000000)⟩, ⟨679, true, (102407/1000000)⟩, ⟨678, true, (64521/500000)⟩, ⟨168, false, (195547/500000)⟩, ⟨356, false, (467813/1000000)⟩, ⟨568, true, (116917/500000)⟩, ⟨179, true, (96233/1000000)⟩, ⟨247, true, (315137/1000000)⟩, ⟨245, true, (75899/200000)⟩, ⟨56, true, (141339/500000)⟩, ⟨157, true, (51999/500000)⟩, ⟨234, true, (18823/125000)⟩, ⟨456, true, (38699/200000)⟩, ⟨356, true, (49487/250000)⟩, ⟨149, true, (24821/250000)⟩, ⟨358, true, (25583/250000)⟩, ⟨38, true, (49871/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 30, 31, 35, 37, 44, 45, 46, 48, 49, 52, 54, 55, 56, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [33, 64, 19], ⟨156, true, (320717/1000000)⟩⟩, ⟨.polynomial 66, [65, 19, 25], ⟨569, true, (161327/500000)⟩⟩, ⟨.polynomial 67, [88, 15, 12, 41, 63], ⟨28, true, (28523/250000)⟩⟩, ⟨.polynomial 3, [17, 82, 42, 35, 58], ⟨36, true, (53501/500000)⟩⟩, ⟨.polynomial 5, [16, 80, 81, 7, 55], ⟨126, true, (152657/1000000)⟩⟩, ⟨.polynomial 6, [82, 7, 16, 81, 56], ⟨269, true, (145267/1000000)⟩⟩, ⟨.polynomial 7, [92, 44, 20, 84, 59], ⟨38, true, (99747/1000000)⟩⟩, ⟨.polynomial 9, [78, 29, 45, 77, 34], ⟨138, true, (65083/500000)⟩⟩]
def state58 : List Endpoint := [⟨138, true, (65083/500000)⟩, ⟨38, true, (99747/1000000)⟩, ⟨269, true, (145267/1000000)⟩, ⟨126, true, (152657/1000000)⟩, ⟨36, true, (53501/500000)⟩, ⟨28, true, (28523/250000)⟩, ⟨569, true, (161327/500000)⟩, ⟨156, true, (320717/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 68, [42, 8, 20, 80, 54], ⟨248, true, (135143/1000000)⟩⟩, ⟨.polynomial 10, [23, 73, 90, 45, 65], ⟨357, true, (32281/200000)⟩⟩, ⟨.polynomial 12, [91, 38, 23, 74, 66], ⟨578, true, (34407/200000)⟩⟩, ⟨.polynomial 13, [96, 48, 91, 23, 70], ⟨129, true, (25407/250000)⟩⟩, ⟨.polynomial 14, [21, 77, 92, 83, 69], ⟨139, true, (61747/500000)⟩⟩, ⟨.polynomial 16, [6, 81, 26, 85, 71], ⟨358, true, (102343/1000000)⟩⟩, ⟨.polynomial 17, [25, 79, 2, 81, 61], ⟨149, true, (49643/500000)⟩⟩, ⟨.polynomial 19, [86, 94, 14, 8, 85, 28, 69], ⟨356, true, (197969/1000000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (197969/1000000)⟩, ⟨149, true, (49643/500000)⟩, ⟨358, true, (102343/1000000)⟩, ⟨139, true, (61747/500000)⟩, ⟨129, true, (25407/250000)⟩, ⟨578, true, (34407/200000)⟩, ⟨357, true, (32281/200000)⟩, ⟨248, true, (135143/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 20, [45, 50, 85, 28, 3, 46, 65], ⟨137, true, (34427/250000)⟩⟩, ⟨.polynomial 78, [42, 27, 23, 93, 96, 92, 65], ⟨67, true, (4837/50000)⟩⟩, ⟨.polynomial 25, [95, 1, 92, 91, 48, 88, 70], ⟨467, true, (64573/500000)⟩⟩, ⟨.polynomial 76, [93, 4, 43, 31, 13, 85, 61], ⟨279, true, (1553/10000)⟩⟩, ⟨.polynomial 70, [92, 15, 11, 90, 98, 21, 46], ⟨234, true, (150679/1000000)⟩⟩, ⟨.polynomial 71, [52, 50, 88, 38, 23, 87, 70], ⟨157, true, (104011/1000000)⟩⟩, ⟨.polynomial 72, [108, 50, 27, 101, 32, 44, 83], ⟨268, true, (26263/250000)⟩⟩, ⟨.polynomial 34, [19, 46, 93], ⟨13, true, (346389/1000000)⟩⟩]
def state60 : List Endpoint := [⟨13, true, (346389/1000000)⟩, ⟨268, true, (26263/250000)⟩, ⟨157, true, (104011/1000000)⟩, ⟨234, true, (150679/1000000)⟩, ⟨279, true, (1553/10000)⟩, ⟨467, true, (64573/500000)⟩, ⟨67, true, (4837/50000)⟩, ⟨137, true, (34427/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 35, [20, 6, 39], ⟨37, true, (309183/1000000)⟩⟩, ⟨.polynomial 73, [106, 7, 89], ⟨56, true, (14137/50000)⟩⟩, ⟨.polynomial 39, [103, 100, 7], ⟨247, true, (157573/500000)⟩⟩, ⟨.polynomial 75, [102, 44, 5], ⟨125, true, (409063/1000000)⟩⟩, ⟨.polynomial 40, [103, 8, 46], ⟨259, true, (375547/1000000)⟩⟩, ⟨.polynomial 41, [103, 6, 54], ⟨278, true, (163547/500000)⟩⟩, ⟨.polynomial 42, [96, 11, 49], ⟨146, true, (69173/200000)⟩⟩, ⟨.polynomial 44, [9, 20, 94], ⟨158, true, (184523/500000)⟩⟩]
def state61 : List Endpoint := [⟨158, true, (184523/500000)⟩, ⟨146, true, (69173/200000)⟩, ⟨278, true, (163547/500000)⟩, ⟨259, true, (375547/1000000)⟩, ⟨125, true, (409063/1000000)⟩, ⟨247, true, (157573/500000)⟩, ⟨56, true, (14137/50000)⟩, ⟨37, true, (309183/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [94, 107, 113, 48, 29, 87], ⟨78, false, (610507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 17, 7, 29, 113, 20, 98], ⟨169, true, (25709/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 24, 115, 9, 114, 21, 99], ⟨179, true, (19247/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [95, 105, 58, 31, 42, 107, 35], ⟨468, true, (170069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [96, 106, 59, 32, 49, 22, 4], ⟨568, true, (23387/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [93, 101, 19, 118, 51, 21], ⟨357, true, (161409/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [94, 102, 20, 119, 45, 106, 2], ⟨478, true, (76887/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [95, 103, 21, 120, 52, 2], ⟨578, true, (172041/1000000)⟩⟩]
def state62 : List Endpoint := [⟨578, true, (172041/1000000)⟩, ⟨478, true, (76887/500000)⟩, ⟨357, true, (161409/1000000)⟩, ⟨568, true, (23387/100000)⟩, ⟨468, true, (170069/1000000)⟩, ⟨179, true, (19247/200000)⟩, ⟨169, true, (25709/250000)⟩, ⟨78, false, (610507/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨578, true, (172041/1000000)⟩, ⟨478, true, (76887/500000)⟩, ⟨357, true, (161409/1000000)⟩, ⟨568, true, (23387/100000)⟩, ⟨468, true, (170069/1000000)⟩, ⟨179, true, (19247/200000)⟩, ⟨169, true, (25709/250000)⟩, ⟨78, false, (610507/1000000)⟩, ⟨158, true, (184523/500000)⟩, ⟨146, true, (69173/200000)⟩, ⟨278, true, (163547/500000)⟩, ⟨259, true, (375547/1000000)⟩, ⟨125, true, (409063/1000000)⟩, ⟨247, true, (157573/500000)⟩, ⟨56, true, (14137/50000)⟩, ⟨13, true, (346389/1000000)⟩, ⟨157, true, (104011/1000000)⟩, ⟨234, true, (150679/1000000)⟩, ⟨279, true, (1553/10000)⟩, ⟨467, true, (64573/500000)⟩, ⟨67, true, (4837/50000)⟩, ⟨356, true, (197969/1000000)⟩, ⟨149, true, (49643/500000)⟩, ⟨358, true, (102343/1000000)⟩, ⟨129, true, (25407/250000)⟩, ⟨138, true, (65083/500000)⟩, ⟨38, true, (99747/1000000)⟩, ⟨126, true, (152657/1000000)⟩, ⟨569, true, (161327/500000)⟩, ⟨237, true, (327097/1000000)⟩, ⟨14, true, (8521/25000)⟩, ⟨25, true, (16149/50000)⟩, ⟨249, true, (702257/1000000)⟩, ⟨124, true, (723569/1000000)⟩, ⟨35, true, (705291/1000000)⟩, ⟨367, true, (105441/1000000)⟩, ⟨127, true, (53013/250000)⟩, ⟨17, true, (3871/25000)⟩, ⟨378, true, (21267/200000)⟩, ⟨678, true, (64521/500000)⟩, ⟨245, true, (75899/200000)⟩, ⟨456, true, (38699/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 32, 33, 35, 38, 44, 48, 50, 51, 52, 54, 55, 57, 60, 61, 65, 71, 75, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [56, 3, 80, 14, 34, 26], ⟨36, true, (107011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [57, 4, 81, 15, 63, 24], ⟨356, false, (467741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [58, 5, 82, 16, 57, 10], ⟨168, false, (97759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 42, 83, 23, 90, 32, 82], ⟨236, true, (6433/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 75, 31, 0, 14, 42, 68], ⟨678, true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 76, 32, 1, 23, 75, 10], ⟨679, true, (102409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [48, 41, 81, 2, 92, 21, 43], ⟨16, true, (146429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [59, 48, 84, 85, 40, 19], ⟨126, true, (152659/1000000)⟩⟩]
def state63 : List Endpoint := [⟨126, true, (152659/1000000)⟩, ⟨16, true, (146429/1000000)⟩, ⟨679, true, (102409/1000000)⟩, ⟨678, true, (12907/100000)⟩, ⟨236, true, (6433/50000)⟩, ⟨168, false, (97759/250000)⟩, ⟨356, false, (467741/1000000)⟩, ⟨36, true, (107011/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 49, 85, 86, 40, 19], ⟨269, true, (145269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 18, 1, 87, 88, 82, 34], ⟨368, true, (96943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 77, 46, 23, 27, 84], ⟨347, true, (1827/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 78, 47, 24, 90, 84, 36], ⟨378, true, (106363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 79, 48, 25, 44, 34], ⟨479, true, (110211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 0, 83, 2, 28, 43, 94], ⟨17, true, (15487/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 1, 84, 3, 85, 23, 20], ⟨167, true, (123723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 0, 34, 82, 83, 81, 43], ⟨579, true, (509/4000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (509/4000)⟩, ⟨167, true, (123723/1000000)⟩, ⟨17, true, (15487/100000)⟩, ⟨479, true, (110211/1000000)⟩, ⟨378, true, (106363/1000000)⟩, ⟨347, true, (1827/10000)⟩, ⟨368, true, (96943/1000000)⟩, ⟨269, true, (145269/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [59, 10, 3, 35, 49, 8, 40], ⟨127, true, (212059/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [63, 2, 82, 33, 48, 103, 102], ⟨27, true, (27397/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 82, 18, 34, 39, 89, 8], ⟨367, true, (26361/250000)⟩⟩, ⟨.polynomial 48, [0, 84], ⟨35, true, (352647/500000)⟩⟩, ⟨.polynomial 49, [85, 15], ⟨58, true, (18223/25000)⟩⟩, ⟨.polynomial 50, [96, 6], ⟨124, true, (723573/1000000)⟩⟩, ⟨.polynomial 52, [4, 104, 98], ⟨25, true, (64597/200000)⟩⟩, ⟨.polynomial 53, [22, 16, 94], ⟨13, true, (8661/25000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (8661/25000)⟩, ⟨25, true, (64597/200000)⟩, ⟨124, true, (723573/1000000)⟩, ⟨58, true, (18223/25000)⟩, ⟨35, true, (352647/500000)⟩, ⟨367, true, (26361/250000)⟩, ⟨27, true, (27397/200000)⟩, ⟨127, true, (212059/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 55, [107, 10, 91], ⟨14, true, (34087/100000)⟩⟩, ⟨.polynomial 56, [109, 105, 29], ⟨48, true, (356069/1000000)⟩⟩, ⟨.polynomial 77, [46, 106, 21], ⟨78, true, (31881/100000)⟩⟩, ⟨.polynomial 57, [23, 104, 48], ⟨235, true, (419629/1000000)⟩⟩, ⟨.polynomial 59, [24, 103, 9], ⟨237, true, (5111/15625)⟩⟩, ⟨.polynomial 61, [105, 12, 45], ⟨125, true, (40907/100000)⟩⟩, ⟨.polynomial 62, [106, 48, 14], ⟨259, true, (7511/20000)⟩⟩, ⟨.polynomial 63, [98, 50, 16], ⟨146, true, (345869/1000000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (345869/1000000)⟩, ⟨259, true, (7511/20000)⟩, ⟨125, true, (40907/100000)⟩, ⟨237, true, (5111/15625)⟩, ⟨235, true, (419629/1000000)⟩, ⟨78, true, (31881/100000)⟩, ⟨48, true, (356069/1000000)⟩, ⟨14, true, (34087/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨146, true, (345869/1000000)⟩, ⟨259, true, (7511/20000)⟩, ⟨125, true, (40907/100000)⟩, ⟨237, true, (5111/15625)⟩, ⟨235, true, (419629/1000000)⟩, ⟨78, true, (31881/100000)⟩, ⟨48, true, (356069/1000000)⟩, ⟨14, true, (34087/100000)⟩, ⟨13, true, (8661/25000)⟩, ⟨25, true, (64597/200000)⟩, ⟨124, true, (723573/1000000)⟩, ⟨58, true, (18223/25000)⟩, ⟨35, true, (352647/500000)⟩, ⟨367, true, (26361/250000)⟩, ⟨27, true, (27397/200000)⟩, ⟨127, true, (212059/1000000)⟩, ⟨579, true, (509/4000)⟩, ⟨167, true, (123723/1000000)⟩, ⟨17, true, (15487/100000)⟩, ⟨479, true, (110211/1000000)⟩, ⟨378, true, (106363/1000000)⟩, ⟨368, true, (96943/1000000)⟩, ⟨269, true, (145269/1000000)⟩, ⟨16, true, (146429/1000000)⟩, ⟨679, true, (102409/1000000)⟩, ⟨678, true, (12907/100000)⟩, ⟨168, false, (97759/250000)⟩, ⟨356, false, (467741/1000000)⟩, ⟨36, true, (107011/1000000)⟩, ⟨478, true, (76887/500000)⟩, ⟨357, true, (161409/1000000)⟩, ⟨568, true, (23387/100000)⟩, ⟨179, true, (19247/200000)⟩, ⟨247, true, (157573/500000)⟩, ⟨157, true, (104011/1000000)⟩, ⟨234, true, (150679/1000000)⟩, ⟨149, true, (49643/500000)⟩, ⟨358, true, (102343/1000000)⟩, ⟨38, true, (99747/1000000)⟩, ⟨245, true, (75899/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 45, 48, 49, 54, 55, 58, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [65, 29, 62], ⟨148, true, (169887/500000)⟩⟩, ⟨.polynomial 65, [35, 64, 18], ⟨156, true, (160367/500000)⟩⟩, ⟨.polynomial 66, [65, 18, 26], ⟨569, true, (322659/1000000)⟩⟩, ⟨.polynomial 67, [87, 14, 12, 41, 63], ⟨28, true, (57049/500000)⟩⟩, ⟨.polynomial 5, [14, 79, 80, 6, 54], ⟨126, true, (7633/50000)⟩⟩, ⟨.polynomial 7, [89, 42, 17, 82, 57], ⟨38, true, (99749/1000000)⟩⟩, ⟨.polynomial 9, [76, 27, 43, 75, 33], ⟨138, true, (130197/1000000)⟩⟩, ⟨.polynomial 68, [42, 6, 17, 78, 53], ⟨248, true, (27037/200000)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (27037/200000)⟩, ⟨138, true, (130197/1000000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨126, true, (7633/50000)⟩, ⟨28, true, (57049/500000)⟩, ⟨569, true, (322659/1000000)⟩, ⟨156, true, (160367/500000)⟩, ⟨148, true, (169887/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 12, [88, 39, 19, 71, 63], ⟨578, true, (86023/500000)⟩⟩, ⟨.polynomial 13, [92, 45, 88, 19, 67], ⟨129, true, (101629/1000000)⟩⟩, ⟨.polynomial 14, [18, 74, 89, 80, 66], ⟨139, true, (123501/1000000)⟩⟩, ⟨.polynomial 16, [5, 78, 22, 82, 68], ⟨358, true, (102347/1000000)⟩⟩, ⟨.polynomial 19, [82, 90, 10, 6, 81, 23, 65], ⟨356, true, (7919/40000)⟩⟩, ⟨.polynomial 20, [45, 48, 81, 23, 2, 46, 61], ⟨137, true, (137723/1000000)⟩⟩, ⟨.polynomial 78, [39, 23, 19, 89, 92, 88, 61], ⟨67, true, (48381/500000)⟩⟩, ⟨.polynomial 25, [91, 1, 88, 87, 48, 84, 66], ⟨467, true, (2583/20000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (2583/20000)⟩, ⟨67, true, (48381/500000)⟩, ⟨137, true, (137723/1000000)⟩, ⟨356, true, (7919/40000)⟩, ⟨358, true, (102347/1000000)⟩, ⟨139, true, (123501/1000000)⟩, ⟨129, true, (101629/1000000)⟩, ⟨578, true, (86023/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 76, [89, 52, 40, 26, 38, 81, 58], ⟨279, true, (19413/125000)⟩⟩, ⟨.polynomial 70, [88, 12, 9, 86, 94, 17, 43], ⟨234, true, (37679/250000)⟩⟩, ⟨.polynomial 71, [57, 50, 84, 33, 19, 83, 66], ⟨157, true, (52007/500000)⟩⟩, ⟨.polynomial 72, [103, 50, 23, 97, 28, 40, 79], ⟨268, true, (52531/500000)⟩⟩, ⟨.polynomial 35, [48, 5, 33], ⟨37, true, (309217/1000000)⟩⟩, ⟨.polynomial 73, [101, 6, 84], ⟨56, true, (141381/500000)⟩⟩, ⟨.polynomial 39, [98, 95, 6], ⟨247, true, (6303/20000)⟩⟩, ⟨.polynomial 41, [96, 3, 48], ⟨278, true, (81783/250000)⟩⟩]
def state69 : List Endpoint := [⟨278, true, (81783/250000)⟩, ⟨247, true, (6303/20000)⟩, ⟨56, true, (141381/500000)⟩, ⟨37, true, (309217/1000000)⟩, ⟨268, true, (52531/500000)⟩, ⟨157, true, (52007/500000)⟩, ⟨234, true, (37679/250000)⟩, ⟨279, true, (19413/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 42, [89, 8, 41], ⟨146, true, (345873/1000000)⟩⟩, ⟨.polynomial 44, [6, 16, 87], ⟨158, true, (18453/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [87, 100, 106, 40, 22, 80], ⟨78, false, (305253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 14, 5, 55, 106, 16, 91], ⟨169, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 58, 108, 7, 107, 17, 92], ⟨179, true, (24059/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [88, 98, 52, 57, 35, 100, 28], ⟨468, true, (170081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [89, 99, 53, 58, 41, 18, 4], ⟨568, true, (233883/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [86, 94, 16, 111, 37, 98, 1], ⟨478, true, (153783/1000000)⟩⟩]
def state70 : List Endpoint := [⟨478, true, (153783/1000000)⟩, ⟨568, true, (233883/1000000)⟩, ⟨468, true, (170081/1000000)⟩, ⟨179, true, (24059/250000)⟩, ⟨169, true, (102839/1000000)⟩, ⟨78, false, (305253/500000)⟩, ⟨158, true, (18453/50000)⟩, ⟨146, true, (345873/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨478, true, (153783/1000000)⟩, ⟨568, true, (233883/1000000)⟩, ⟨468, true, (170081/1000000)⟩, ⟨179, true, (24059/250000)⟩, ⟨169, true, (102839/1000000)⟩, ⟨78, false, (305253/500000)⟩, ⟨158, true, (18453/50000)⟩, ⟨146, true, (345873/1000000)⟩, ⟨278, true, (81783/250000)⟩, ⟨247, true, (6303/20000)⟩, ⟨56, true, (141381/500000)⟩, ⟨157, true, (52007/500000)⟩, ⟨234, true, (37679/250000)⟩, ⟨279, true, (19413/125000)⟩, ⟨467, true, (2583/20000)⟩, ⟨67, true, (48381/500000)⟩, ⟨356, true, (7919/40000)⟩, ⟨358, true, (102347/1000000)⟩, ⟨129, true, (101629/1000000)⟩, ⟨138, true, (130197/1000000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨126, true, (7633/50000)⟩, ⟨569, true, (322659/1000000)⟩, ⟨237, true, (5111/15625)⟩, ⟨14, true, (34087/100000)⟩, ⟨13, true, (8661/25000)⟩, ⟨25, true, (64597/200000)⟩, ⟨124, true, (723573/1000000)⟩, ⟨58, true, (18223/25000)⟩, ⟨35, true, (352647/500000)⟩, ⟨367, true, (26361/250000)⟩, ⟨127, true, (212059/1000000)⟩, ⟨17, true, (15487/100000)⟩, ⟨479, true, (110211/1000000)⟩, ⟨378, true, (106363/1000000)⟩, ⟨678, true, (12907/100000)⟩, ⟨149, true, (49643/500000)⟩, ⟨245, true, (75899/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 22, 25, 26, 27, 29, 35, 39, 40, 41, 42, 43, 44, 45, 47, 50, 51, 52, 57, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [53, 60, 15, 77, 28, 1], ⟨578, true, (172049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [53, 2, 76, 11, 30, 21], ⟨36, true, (53507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [54, 3, 77, 12, 59, 19], ⟨356, false, (93543/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [55, 4, 78, 13, 54, 9], ⟨168, false, (48877/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 39, 79, 19, 85, 27, 78], ⟨236, true, (128661/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 71, 26, 0, 13, 39, 64], ⟨678, true, (64541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 72, 27, 1, 19, 71, 9], ⟨679, true, (10241/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [45, 37, 77, 2, 87, 32, 39], ⟨16, true, (36611/250000)⟩⟩]
def state71 : List Endpoint := [⟨16, true, (36611/250000)⟩, ⟨679, true, (10241/100000)⟩, ⟨678, true, (64541/500000)⟩, ⟨236, true, (128661/1000000)⟩, ⟨168, false, (48877/125000)⟩, ⟨356, false, (93543/200000)⟩, ⟨36, true, (53507/500000)⟩, ⟨578, true, (172049/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 15, 29, 81, 82, 76, 27], ⟨368, true, (48473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 71, 40, 18, 21, 78], ⟨347, true, (91353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 72, 41, 19, 84, 78, 29], ⟨378, true, (53187/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 44, 76, 1, 36, 35, 87], ⟨17, true, (484/3125)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 45, 77, 2, 78, 19, 16], ⟨167, true, (4949/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 0, 27, 75, 76, 74, 35], ⟨579, true, (127251/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 7, 47, 28, 41, 35, 32], ⟨127, true, (106031/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [57, 2, 75, 26, 41, 95, 94], ⟨27, true, (136987/1000000)⟩⟩]
def state72 : List Endpoint := [⟨27, true, (136987/1000000)⟩, ⟨127, true, (106031/500000)⟩, ⟨579, true, (127251/1000000)⟩, ⟨167, true, (4949/40000)⟩, ⟨17, true, (484/3125)⟩, ⟨378, true, (53187/500000)⟩, ⟨347, true, (91353/500000)⟩, ⟨368, true, (48473/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 75, 15, 27, 32, 82, 7], ⟨367, true, (21089/200000)⟩⟩, ⟨.polynomial 48, [0, 77], ⟨35, true, (141059/200000)⟩⟩, ⟨.polynomial 49, [78, 12], ⟨58, true, (182233/250000)⟩⟩, ⟨.polynomial 50, [89, 6], ⟨124, true, (28943/40000)⟩⟩, ⟨.polynomial 51, [90, 13], ⟨249, true, (35113/50000)⟩⟩, ⟨.polynomial 52, [5, 98, 92], ⟨25, true, (322987/1000000)⟩⟩, ⟨.polynomial 53, [20, 14, 88], ⟨13, true, (173229/500000)⟩⟩, ⟨.polynomial 56, [101, 98, 25], ⟨48, true, (356081/1000000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (356081/1000000)⟩, ⟨13, true, (173229/500000)⟩, ⟨25, true, (322987/1000000)⟩, ⟨249, true, (35113/50000)⟩, ⟨124, true, (28943/40000)⟩, ⟨58, true, (182233/250000)⟩, ⟨35, true, (141059/200000)⟩, ⟨367, true, (21089/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 77, [39, 99, 18], ⟨78, true, (79711/250000)⟩⟩, ⟨.polynomial 57, [20, 97, 41], ⟨235, true, (104909/250000)⟩⟩, ⟨.polynomial 59, [21, 96, 9], ⟨237, true, (163553/500000)⟩⟩, ⟨.polynomial 61, [98, 12, 38], ⟨125, true, (102269/250000)⟩⟩, ⟨.polynomial 62, [99, 41, 14], ⟨259, true, (75111/200000)⟩⟩, ⟨.polynomial 63, [91, 43, 16], ⟨146, true, (2767/8000)⟩⟩, ⟨.polynomial 64, [92, 30, 89], ⟨148, true, (339783/1000000)⟩⟩, ⟨.polynomial 65, [42, 91, 18], ⟨156, true, (320739/1000000)⟩⟩]
def state74 : List Endpoint := [⟨156, true, (320739/1000000)⟩, ⟨148, true, (339783/1000000)⟩, ⟨146, true, (2767/8000)⟩, ⟨259, true, (75111/200000)⟩, ⟨125, true, (102269/250000)⟩, ⟨237, true, (163553/500000)⟩, ⟨235, true, (104909/250000)⟩, ⟨78, true, (79711/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨156, true, (320739/1000000)⟩, ⟨148, true, (339783/1000000)⟩, ⟨146, true, (2767/8000)⟩, ⟨259, true, (75111/200000)⟩, ⟨125, true, (102269/250000)⟩, ⟨237, true, (163553/500000)⟩, ⟨235, true, (104909/250000)⟩, ⟨78, true, (79711/250000)⟩, ⟨48, true, (356081/1000000)⟩, ⟨13, true, (173229/500000)⟩, ⟨25, true, (322987/1000000)⟩, ⟨249, true, (35113/50000)⟩, ⟨124, true, (28943/40000)⟩, ⟨58, true, (182233/250000)⟩, ⟨35, true, (141059/200000)⟩, ⟨367, true, (21089/200000)⟩, ⟨27, true, (136987/1000000)⟩, ⟨127, true, (106031/500000)⟩, ⟨579, true, (127251/1000000)⟩, ⟨167, true, (4949/40000)⟩, ⟨17, true, (484/3125)⟩, ⟨378, true, (53187/500000)⟩, ⟨368, true, (48473/500000)⟩, ⟨16, true, (36611/250000)⟩, ⟨679, true, (10241/100000)⟩, ⟨678, true, (64541/500000)⟩, ⟨168, false, (48877/125000)⟩, ⟨356, false, (93543/200000)⟩, ⟨36, true, (53507/500000)⟩, ⟨568, true, (233883/1000000)⟩, ⟨179, true, (24059/250000)⟩, ⟨247, true, (6303/20000)⟩, ⟨234, true, (37679/250000)⟩, ⟨358, true, (102347/1000000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨149, true, (49643/500000)⟩, ⟨245, true, (75899/200000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52078164291/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20481775290387/31375000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26606593/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 33, 35, 41, 44, 49, 52, 68, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 66, [56, 18, 24], ⟨569, true, (322661/1000000)⟩⟩, ⟨.polynomial 67, [77, 14, 11, 35, 54], ⟨28, true, (1141/10000)⟩⟩, ⟨.polynomial 5, [14, 70, 71, 6, 46], ⟨126, true, (152661/1000000)⟩⟩, ⟨.polynomial 7, [79, 36, 17, 73, 49], ⟨38, true, (399/4000)⟩⟩, ⟨.polynomial 9, [67, 26, 37, 66, 31], ⟨138, true, (130209/1000000)⟩⟩, ⟨.polynomial 68, [37, 6, 17, 69, 45], ⟨248, true, (135201/1000000)⟩⟩, ⟨.polynomial 79, [37, 41, 17, 64, 49], ⟨479, true, (27553/250000)⟩⟩, ⟨.polynomial 12, [80, 36, 20, 63, 56], ⟨578, true, (172051/1000000)⟩⟩]
def state75 : List Endpoint := [⟨578, true, (172051/1000000)⟩, ⟨479, true, (27553/250000)⟩, ⟨248, true, (135201/1000000)⟩, ⟨138, true, (130209/1000000)⟩, ⟨38, true, (399/4000)⟩, ⟨126, true, (152661/1000000)⟩, ⟨28, true, (1141/10000)⟩, ⟨569, true, (322661/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 14, [17, 65, 80, 71, 58], ⟨139, true, (7719/62500)⟩⟩, ⟨.polynomial 16, [5, 69, 22, 73, 60], ⟨358, true, (25587/250000)⟩⟩, ⟨.polynomial 19, [73, 81, 10, 6, 72, 23, 57], ⟨356, true, (98989/500000)⟩⟩, ⟨.polynomial 20, [41, 43, 72, 23, 2, 42, 53], ⟨137, true, (137729/1000000)⟩⟩, ⟨.polynomial 78, [37, 22, 19, 80, 83, 79, 53], ⟨67, true, (96771/1000000)⟩⟩, ⟨.polynomial 25, [82, 1, 79, 78, 44, 75, 58], ⟨467, true, (129151/1000000)⟩⟩, ⟨.polynomial 70, [78, 11, 8, 76, 84, 16, 40], ⟨234, true, (150729/1000000)⟩⟩, ⟨.polynomial 71, [51, 45, 74, 32, 18, 73, 57], ⟨157, true, (6501/62500)⟩⟩]
def state76 : List Endpoint := [⟨157, true, (6501/62500)⟩, ⟨234, true, (150729/1000000)⟩, ⟨467, true, (129151/1000000)⟩, ⟨67, true, (96771/1000000)⟩, ⟨137, true, (137729/1000000)⟩, ⟨356, true, (98989/500000)⟩, ⟨358, true, (25587/250000)⟩, ⟨139, true, (7719/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 72, [92, 45, 22, 87, 26, 38, 69], ⟨268, true, (21013/200000)⟩⟩, ⟨.polynomial 73, [90, 4, 73], ⟨56, true, (282771/1000000)⟩⟩, ⟨.polynomial 39, [87, 84, 4], ⟨247, true, (315151/1000000)⟩⟩, ⟨.polynomial 75, [86, 36, 3], ⟨125, true, (204539/500000)⟩⟩, ⟨.polynomial 41, [86, 3, 45], ⟨278, true, (327147/1000000)⟩⟩, ⟨.polynomial 42, [79, 7, 40], ⟨146, true, (86469/250000)⟩⟩, ⟨.polynomial 44, [6, 14, 77], ⟨158, true, (369067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [77, 90, 96, 39, 21, 71], ⟨78, false, (122101/200000)⟩⟩]
def state77 : List Endpoint := [⟨78, false, (122101/200000)⟩, ⟨158, true, (369067/1000000)⟩, ⟨146, true, (86469/250000)⟩, ⟨278, true, (327147/1000000)⟩, ⟨125, true, (204539/500000)⟩, ⟨247, true, (315151/1000000)⟩, ⟨56, true, (282771/1000000)⟩, ⟨268, true, (21013/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨78, false, (122101/200000)⟩, ⟨158, true, (369067/1000000)⟩, ⟨146, true, (86469/250000)⟩, ⟨278, true, (327147/1000000)⟩, ⟨125, true, (204539/500000)⟩, ⟨247, true, (315151/1000000)⟩, ⟨56, true, (282771/1000000)⟩, ⟨157, true, (6501/62500)⟩, ⟨234, true, (150729/1000000)⟩, ⟨67, true, (96771/1000000)⟩, ⟨356, true, (98989/500000)⟩, ⟨358, true, (25587/250000)⟩, ⟨139, true, (7719/62500)⟩, ⟨479, true, (27553/250000)⟩, ⟨138, true, (130209/1000000)⟩, ⟨38, true, (399/4000)⟩, ⟨126, true, (152661/1000000)⟩, ⟨569, true, (322661/1000000)⟩, ⟨148, true, (339783/1000000)⟩, ⟨237, true, (163553/500000)⟩, ⟨48, true, (356081/1000000)⟩, ⟨13, true, (173229/500000)⟩, ⟨58, true, (182233/250000)⟩, ⟨367, true, (21089/200000)⟩, ⟨127, true, (106031/500000)⟩, ⟨17, true, (484/3125)⟩, ⟨378, true, (53187/500000)⟩, ⟨16, true, (36611/250000)⟩, ⟨679, true, (10241/100000)⟩, ⟨678, true, (64541/500000)⟩, ⟨36, true, (53507/500000)⟩, ⟨237, false, (294981/500000)⟩, ⟨158, false, (3218583499/3937562500)⟩, ⟨349, false, (10381324873/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26125903022447/50200000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (7273781/15687500)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 17, 19, 20, 21, 23, 25, 29, 32, 33, 37, 39, 41, 44, 45, 47, 48, 49, 52, 61, 62, 63, 67, 68, 69, 72, 73, 76, 77, 79, 80, 81, 82, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [40, 10, 6, 30, 54, 12, 43], ⟨169, true, (102841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [40, 47, 28, 31, 21, 48, 19], ⟨468, true, (34017/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 48, 29, 32, 24, 13, 3], ⟨568, true, (233887/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [41, 45, 12, 58, 25, 0], ⟨578, true, (43013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 33, 57, 13, 62, 23, 56], ⟨236, true, (64331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [41, 51, 21, 0, 8, 31, 46], ⟨678, true, (129087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [37, 29, 55, 1, 63, 27, 31], ⟨16, true, (146449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [41, 9, 23, 58, 59, 54, 21], ⟨368, true, (24237/250000)⟩⟩]
def state78 : List Endpoint := [⟨368, true, (24237/250000)⟩, ⟨16, true, (146449/1000000)⟩, ⟨678, true, (129087/1000000)⟩, ⟨236, true, (64331/500000)⟩, ⟨578, true, (43013/250000)⟩, ⟨568, true, (233887/1000000)⟩, ⟨468, true, (34017/200000)⟩, ⟨169, true, (102841/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [42, 52, 32, 13, 16, 56], ⟨347, true, (45677/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 22, 54, 0, 55, 11, 8], ⟨167, true, (61863/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 51, 6, 17, 20, 56, 2], ⟨367, true, (52723/500000)⟩⟩, ⟨.polynomial 48, [0, 53], ⟨35, true, (44081/62500)⟩⟩, ⟨.polynomial 49, [54, 6], ⟨58, true, (728937/1000000)⟩⟩, ⟨.polynomial 50, [62, 3], ⟨124, true, (90447/125000)⟩⟩, ⟨.polynomial 56, [70, 67, 12], ⟨48, true, (71217/200000)⟩⟩, ⟨.polynomial 3, [3, 68, 30, 21, 52], ⟨36, true, (13377/125000)⟩⟩]
def state79 : List Endpoint := [⟨36, true, (13377/125000)⟩, ⟨48, true, (71217/200000)⟩, ⟨124, true, (90447/125000)⟩, ⟨58, true, (728937/1000000)⟩, ⟨35, true, (44081/62500)⟩, ⟨367, true, (52723/500000)⟩, ⟨167, true, (61863/500000)⟩, ⟨347, true, (45677/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨36, true, (13377/125000)⟩, ⟨48, true, (71217/200000)⟩, ⟨124, true, (90447/125000)⟩, ⟨58, true, (728937/1000000)⟩, ⟨16, true, (146449/1000000)⟩, ⟨236, true, (64331/500000)⟩, ⟨125, true, (204539/500000)⟩, ⟨569, true, (322661/1000000)⟩, ⟨679, true, (10241/100000)⟩, ⟨245, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 9, 11, 20, 33, 44, 51, 59, 62, 66, 67] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 5, [2, 12, 13, 6, 9], ⟨126, true, (76331/500000)⟩⟩, ⟨.polynomial 34, [1, 5, 12], ⟨13, true, (69293/200000)⟩⟩, ⟨.polynomial 80, [7, 1, 13], ⟨123, true, (93581/250000)⟩⟩]
def state80 : List Endpoint := [⟨123, true, (93581/250000)⟩, ⟨13, true, (69293/200000)⟩, ⟨126, true, (76331/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-69293/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-71217/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-728937/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-93581/250000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-90447/125000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-322661/1000000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-10241/100000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (69293/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((69293/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (71217/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((71217/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (728937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((728937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (93581/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((93581/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (90447/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((90447/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (322661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((322661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (10241/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((10241/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(481209/1000000)), ((31/251),(11063/25000)), ((22023/40000),(220/251)), ((119797/250000),(220/251)), ((263673/500000),(220/251)), ((602183/1000000),(220/251)), ((303939/1000000),(110777/200000)), ((43301/200000),(466451/1000000)), ((59079/200000),(83581/125000)), ((115879/250000),(156699/200000)), ((800731/1000000),1), ((31/251),(403317/1000000)), ((31/251),(14521/31250)), ((764343/1000000),1)]

def box0 : Box := [((31/251),(481209/1000000)), ((31/251),(55317/125000)), ((22023/40000),(220/251)), ((479001/1000000),(220/251)), ((263673/500000),(220/251)), ((602183/1000000),(220/251)), ((303927/1000000),(110777/200000)), ((43301/200000),(466463/1000000)), ((36907/125000),(83581/125000)), ((115879/250000),(156699/200000)), ((800731/1000000),1), ((31/251),(403347/1000000)), ((31/251),(7261/15625)), ((764343/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(481209/1000000)⟩, ⟨1,3,true,(479001/1000000)⟩, ⟨2,10,true,(800731/1000000)⟩, ⟨2,11,false,(403347/1000000)⟩, ⟨3,2,true,(22023/40000)⟩, ⟨4,5,true,(602183/1000000)⟩, ⟨5,13,true,(764343/1000000)⟩, ⟨6,4,true,(263673/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmpmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,12,false,(14521/31250)⟩, ⟨7,8,true,(59079/200000)⟩, ⟨8,1,false,(11063/25000)⟩, ⟨8,6,true,(303939/1000000)⟩, ⟨1,3,true,(119797/250000)⟩, ⟨2,11,false,(403317/1000000)⟩, ⟨9,7,false,(466451/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6357273974261/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1778004385851/50200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-265795367/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((56342363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-119477438627/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((676609981889/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-748352633/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2704276577/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-134030395561/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-6154671526923/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((649197836973/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4666036511452503/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((21428457670369/31375000000000))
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

def seeds : List Endpoint := [⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (41860644541/63001000000)⟩, ⟨138, false, (6184384823041/10040000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51538209577/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨24, false, (4117219068083/6275000000000)⟩, ⟨23, false, (90948501/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (43727095861409/125500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (416360349/3937562500)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (46019792437909/125500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51495414077/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51495414077/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (41860644541/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((41860644541/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (6184384823041/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((6184384823041/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2075879037/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2075879037/2520040000))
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
    cap_seed hs (2,1,8) false (51538209577/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51538209577/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (26038860387/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26038860387/31500500000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (21428457670369/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((21428457670369/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (26071973762357/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((26071973762357/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (4087235093083/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4087235093083/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (4117219068083/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((4117219068083/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (90948501/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((90948501/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (43727095861409/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-43727095861409/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (416360349/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-416360349/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (26616789/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-26616789/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (124089033/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-124089033/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (46019792437909/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-46019792437909/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 5 0 6 7 8
def clause : Clause := [[(1,[67, 258]), (-1,[678, 25]), (-1,[78, 256]), (-1,[68, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 78, 71], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [60, 56, 41], ⟨245, true, (14587/50000)⟩⟩, ⟨.polynomial 2, [13, 60, 39], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [83, 69, 80, 74, 19], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [64, 59, 63, 60, 16], ⟨126, true, (9027/62500)⟩⟩, ⟨.polynomial 5, [64, 58, 62, 60, 17], ⟨269, true, (132491/1000000)⟩⟩, ⟨.polynomial 6, [90, 52, 86, 68, 20], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [87, 52, 3, 54, 28], ⟨356, true, (180731/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (180731/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (132491/1000000)⟩, ⟨126, true, (9027/62500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨127, false, (100899/200000)⟩, ⟨245, true, (14587/50000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [73, 56, 70, 57, 11], ⟨234, true, (29191/250000)⟩⟩, ⟨.polynomial 9, [56, 52, 55, 54, 8], ⟨138, true, (22977/200000)⟩⟩, ⟨.polynomial 10, [90, 41, 80, 2, 27], ⟨357, true, (78317/500000)⟩⟩, ⟨.polynomial 11, [93, 47, 79, 71, 31], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [91, 44, 80, 59, 30], ⟨139, true, (114027/1000000)⟩⟩, ⟨.polynomial 13, [71, 41, 63, 50, 10], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [7, 53, 83, 62, 33], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [72, 47, 3, 53, 23], ⟨149, true, (97719/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨139, true, (114027/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (78317/500000)⟩, ⟨138, true, (22977/200000)⟩, ⟨234, true, (29191/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 82, 51, 9, 61, 85, 31], ⟨356, true, (37443/200000)⟩⟩, ⟨.polynomial 17, [44, 8, 59, 77, 4, 75, 27], ⟨137, true, (61161/500000)⟩⟩, ⟨.polynomial 18, [97, 73, 63, 101, 14, 74, 32], ⟨16, true, (14899/125000)⟩⟩, ⟨.polynomial 19, [93, 9, 85, 68, 91, 64, 40], ⟨468, true, (62583/500000)⟩⟩, ⟨.polynomial 20, [91, 10, 86, 67, 89, 65, 41], ⟨568, true, (221071/1000000)⟩⟩, ⟨.polynomial 21, [19, 66, 76, 70, 80, 68, 34], ⟨456, true, (92743/500000)⟩⟩, ⟨.polynomial 22, [81, 4, 74, 71, 80, 67, 35], ⟨467, true, (63107/500000)⟩⟩, ⟨.polynomial 23, [106, 65, 77, 99, 93, 84, 27], ⟨27, true, (6461/62500)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (6461/62500)⟩, ⟨467, true, (63107/500000)⟩, ⟨456, true, (92743/500000)⟩, ⟨568, true, (221071/1000000)⟩, ⟨468, true, (62583/500000)⟩, ⟨16, true, (14899/125000)⟩, ⟨137, true, (61161/500000)⟩, ⟨356, true, (37443/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 8, 66, 84, 85, 61, 30], ⟨279, true, (26869/200000)⟩⟩, ⟨.polynomial 25, [10, 92, 94, 69, 18, 56, 47], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 26, [86, 52, 10, 78, 14, 3, 36], ⟨167, true, (98001/1000000)⟩⟩, ⟨.polynomial 27, [87, 53, 64, 21, 85, 56, 29], ⟨127, true, (154731/1000000)⟩⟩, ⟨.polynomial 28, [4, 98, 82], ⟨25, true, (9043/31250)⟩⟩, ⟨.polynomial 29, [51, 99, 18], ⟨37, false, (626861/1000000)⟩⟩, ⟨.polynomial 30, [26, 11, 75], ⟨13, true, (315431/1000000)⟩⟩, ⟨.polynomial 31, [27, 98, 75], ⟨37, true, (289239/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (289239/1000000)⟩, ⟨13, true, (315431/1000000)⟩, ⟨37, false, (626861/1000000)⟩, ⟨25, true, (9043/31250)⟩, ⟨127, true, (154731/1000000)⟩, ⟨167, true, (98001/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (26869/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 98, 12], ⟨48, true, (155583/500000)⟩⟩, ⟨.polynomial 33, [97, 88, 16], ⟨235, true, (74643/200000)⟩⟩, ⟨.polynomial 34, [93, 89, 12], ⟨245, true, (185743/500000)⟩⟩, ⟨.polynomial 35, [94, 87, 12], ⟨247, true, (156107/500000)⟩⟩, ⟨.polynomial 36, [88, 87, 10], ⟨278, true, (140159/500000)⟩⟩, ⟨.polynomial 37, [74, 14, 10], ⟨146, true, (63443/200000)⟩⟩, ⟨.polynomial 38, [75, 24, 66], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 39, [6, 63], ⟨248, true, (11159/100000)⟩⟩]
def state4 : List Endpoint := [⟨248, true, (11159/100000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (63443/200000)⟩, ⟨278, true, (140159/500000)⟩, ⟨247, true, (156107/500000)⟩, ⟨245, true, (185743/500000)⟩, ⟨235, true, (74643/200000)⟩, ⟨48, true, (155583/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨248, true, (11159/100000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (63443/200000)⟩, ⟨278, true, (140159/500000)⟩, ⟨247, true, (156107/500000)⟩, ⟨245, true, (185743/500000)⟩, ⟨235, true, (74643/200000)⟩, ⟨48, true, (155583/500000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (315431/1000000)⟩, ⟨37, false, (626861/1000000)⟩, ⟨25, true, (9043/31250)⟩, ⟨127, true, (154731/1000000)⟩, ⟨279, true, (26869/200000)⟩, ⟨27, true, (6461/62500)⟩, ⟨467, true, (63107/500000)⟩, ⟨456, true, (92743/500000)⟩, ⟨568, true, (221071/1000000)⟩, ⟨16, true, (14899/125000)⟩, ⟨356, true, (37443/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (114027/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (78317/500000)⟩, ⟨138, true, (22977/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (9027/62500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51538209577/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨23, false, (90948501/251000000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (43727095861409/125500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 33, 35, 36, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 68, 70, 71, 72, 73, 74, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 92, 94, 95, 97, 99, 100, 102, 106, 107, 108, 109, 110, 111, 113, 114, 115, 120, 121, 122, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [9, 10], ⟨17, true, (24429/200000)⟩⟩, ⟨.polynomial 41, [7, 39], ⟨234, true, (124047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [51, 70, 80, 16, 52, 42], ⟨237, false, (589701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 22, 82, 31, 79, 25, 57], ⟨169, true, (99693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 28, 82, 12, 80, 26, 58], ⟨179, true, (95231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 68, 23, 33, 12, 70, 6], ⟨468, true, (154379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [52, 63, 5, 86, 32, 71, 31], ⟨378, true, (96221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [50, 60, 82, 85, 14, 66, 1], ⟨478, true, (8941/62500)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (8941/62500)⟩, ⟨378, true, (96221/1000000)⟩, ⟨468, true, (154379/1000000)⟩, ⟨179, true, (95231/1000000)⟩, ⟨169, true, (99693/1000000)⟩, ⟨237, false, (589701/1000000)⟩, ⟨234, true, (124047/1000000)⟩, ⟨17, true, (24429/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [51, 61, 83, 86, 85, 25], ⟨578, true, (163857/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [51, 26, 83, 88, 92, 35], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 27, 84, 89, 96, 16, 83], ⟨236, true, (30683/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [53, 28, 85, 90, 59, 32], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [54, 29, 86, 91, 53, 67], ⟨168, false, (396437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 76, 40, 2, 16, 6, 64], ⟨678, true, (1201/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 77, 41, 3, 27, 75, 9], ⟨679, true, (2481/25000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [12, 77, 82, 4, 100, 24, 14], ⟨16, true, (2096/15625)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (2096/15625)⟩, ⟨679, true, (2481/25000)⟩, ⟨678, true, (1201/10000)⟩, ⟨168, false, (396437/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (30683/250000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (163857/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [54, 32, 85, 87, 53, 76], ⟨146, false, (38811/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [55, 33, 86, 88, 53, 75], ⟨469, false, (62513/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 20, 45, 89, 91, 83, 43], ⟨368, true, (47661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 76, 31, 23, 17, 85], ⟨347, true, (189263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [57, 77, 32, 24, 93, 85, 45], ⟨378, true, (20159/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 78, 33, 25, 91, 41], ⟨479, true, (27111/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [53, 0, 83, 2, 31, 104, 98], ⟨17, true, (143281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 1, 84, 3, 86, 25, 19], ⟨167, true, (119851/1000000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (119851/1000000)⟩, ⟨17, true, (143281/1000000)⟩, ⟨479, true, (27111/250000)⟩, ⟨378, true, (20159/200000)⟩, ⟨347, true, (189263/1000000)⟩, ⟨368, true, (47661/500000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 0, 39, 81, 82, 78, 76], ⟨579, true, (15107/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 10, 3, 40, 97, 52, 48], ⟨127, true, (25017/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [56, 2, 79, 82, 37, 111, 110], ⟨27, true, (129383/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [56, 78, 18, 83, 46, 90, 8], ⟨367, true, (103983/1000000)⟩⟩, ⟨.polynomial 42, [0, 81], ⟨35, true, (703833/1000000)⟩⟩, ⟨.polynomial 43, [82, 15], ⟨58, true, (14399/20000)⟩⟩, ⟨.polynomial 44, [97, 6], ⟨124, true, (719701/1000000)⟩⟩, ⟨.polynomial 45, [98, 16], ⟨249, true, (69909/100000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (69909/100000)⟩, ⟨124, true, (719701/1000000)⟩, ⟨58, true, (14399/20000)⟩, ⟨35, true, (703833/1000000)⟩, ⟨367, true, (103983/1000000)⟩, ⟨27, true, (129383/1000000)⟩, ⟨127, true, (25017/125000)⟩, ⟨579, true, (15107/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨249, true, (69909/100000)⟩, ⟨124, true, (719701/1000000)⟩, ⟨58, true, (14399/20000)⟩, ⟨35, true, (703833/1000000)⟩, ⟨367, true, (103983/1000000)⟩, ⟨27, true, (129383/1000000)⟩, ⟨127, true, (25017/125000)⟩, ⟨579, true, (15107/125000)⟩, ⟨167, true, (119851/1000000)⟩, ⟨17, true, (143281/1000000)⟩, ⟨378, true, (20159/200000)⟩, ⟨368, true, (47661/500000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨16, true, (2096/15625)⟩, ⟨679, true, (2481/25000)⟩, ⟨678, true, (1201/10000)⟩, ⟨168, false, (396437/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (30683/250000)⟩, ⟨36, true, (1634/15625)⟩, ⟨478, true, (8941/62500)⟩, ⟨468, true, (154379/1000000)⟩, ⟨179, true, (95231/1000000)⟩, ⟨237, false, (589701/1000000)⟩, ⟨248, true, (11159/100000)⟩, ⟨247, true, (156107/500000)⟩, ⟨245, true, (185743/500000)⟩, ⟨279, true, (26869/200000)⟩, ⟨467, true, (63107/500000)⟩, ⟨568, true, (221071/1000000)⟩, ⟨356, true, (37443/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (9027/62500)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (51538209577/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 32, 36, 37, 45, 47, 49, 51, 52, 53, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 110, 111, 112, 113, 116, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [5, 77, 70], ⟨25, true, (315383/1000000)⟩⟩, ⟨.polynomial 47, [21, 15, 66], ⟨13, true, (8293/25000)⟩⟩, ⟨.polynomial 48, [22, 77, 6], ⟨37, true, (301559/1000000)⟩⟩, ⟨.polynomial 49, [82, 12, 64], ⟨14, true, (329281/1000000)⟩⟩, ⟨.polynomial 50, [84, 78, 26], ⟨48, true, (340379/1000000)⟩⟩, ⟨.polynomial 51, [24, 76, 36], ⟨235, true, (402947/1000000)⟩⟩, ⟨.polynomial 52, [25, 41, 71], ⟨123, true, (90041/250000)⟩⟩, ⟨.polynomial 53, [26, 76, 11], ⟨237, true, (63943/200000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (63943/200000)⟩, ⟨123, true, (90041/250000)⟩, ⟨235, true, (402947/1000000)⟩, ⟨48, true, (340379/1000000)⟩, ⟨14, true, (329281/1000000)⟩, ⟨37, true, (301559/1000000)⟩, ⟨13, true, (8293/25000)⟩, ⟨25, true, (315383/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [78, 14, 68], ⟨125, true, (48267/125000)⟩⟩, ⟨.polynomial 55, [79, 37, 16], ⟨259, true, (348201/1000000)⟩⟩, ⟨.polynomial 56, [71, 39, 18], ⟨146, true, (67813/200000)⟩⟩, ⟨.polynomial 57, [72, 32, 68], ⟨148, true, (10283/31250)⟩⟩, ⟨.polynomial 58, [72, 70, 20], ⟨156, true, (305851/1000000)⟩⟩, ⟨.polynomial 59, [71, 20, 28], ⟨569, true, (39137/125000)⟩⟩, ⟨.polynomial 60, [97, 16, 13, 48, 69], ⟨28, true, (27841/250000)⟩⟩, ⟨.polynomial 3, [18, 89, 49, 93, 64], ⟨36, true, (105619/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (105619/1000000)⟩, ⟨28, true, (27841/250000)⟩, ⟨569, true, (39137/125000)⟩, ⟨156, true, (305851/1000000)⟩, ⟨148, true, (10283/31250)⟩, ⟨146, true, (67813/200000)⟩, ⟨259, true, (348201/1000000)⟩, ⟨125, true, (48267/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [9, 41, 89, 17, 56], ⟨234, true, (32737/250000)⟩⟩, ⟨.polynomial 4, [18, 88, 89, 8, 62], ⟨126, true, (150579/1000000)⟩⟩, ⟨.polynomial 5, [90, 8, 18, 89, 63], ⟨269, true, (142607/1000000)⟩⟩, ⟨.polynomial 6, [102, 52, 22, 92, 66], ⟨38, true, (49499/500000)⟩⟩, ⟨.polynomial 9, [86, 31, 53, 85, 38], ⟨138, true, (125961/1000000)⟩⟩, ⟨.polynomial 62, [4, 9, 22, 88, 60], ⟨248, true, (31381/250000)⟩⟩, ⟨.polynomial 10, [25, 80, 99, 53, 72], ⟨357, true, (39889/250000)⟩⟩, ⟨.polynomial 63, [100, 53, 25, 81, 73], ⟨578, true, (21063/125000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (21063/125000)⟩, ⟨357, true, (39889/250000)⟩, ⟨248, true, (31381/250000)⟩, ⟨138, true, (125961/1000000)⟩, ⟨38, true, (49499/500000)⟩, ⟨269, true, (142607/1000000)⟩, ⟨126, true, (150579/1000000)⟩, ⟨234, true, (32737/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [106, 56, 100, 25, 77], ⟨129, true, (100957/1000000)⟩⟩, ⟨.polynomial 12, [23, 84, 101, 91, 76], ⟨139, true, (7591/62500)⟩⟩, ⟨.polynomial 14, [6, 89, 28, 93, 78], ⟨358, true, (50573/500000)⟩⟩, ⟨.polynomial 15, [27, 86, 2, 89, 68], ⟨149, true, (24703/250000)⟩⟩, ⟨.polynomial 16, [94, 102, 15, 8, 93, 30, 76], ⟨356, true, (24327/125000)⟩⟩, ⟨.polynomial 17, [52, 12, 93, 30, 3, 55, 72], ⟨137, true, (66927/500000)⟩⟩, ⟨.polynomial 64, [14, 100, 34, 29, 27, 101, 77], ⟨67, true, (46921/500000)⟩⟩, ⟨.polynomial 20, [109, 10, 105, 97, 33, 96, 85], ⟨568, true, (22941/100000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (22941/100000)⟩, ⟨67, true, (46921/500000)⟩, ⟨137, true, (66927/500000)⟩, ⟨356, true, (24327/125000)⟩, ⟨149, true, (24703/250000)⟩, ⟨358, true, (50573/500000)⟩, ⟨139, true, (7591/62500)⟩, ⟨129, true, (100957/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [59, 97, 103, 100, 104, 98, 78], ⟨456, true, (196723/1000000)⟩⟩, ⟨.polynomial 22, [105, 3, 102, 101, 59, 98, 79], ⟨467, true, (132519/1000000)⟩⟩, ⟨.polynomial 65, [103, 6, 49, 35, 15, 95, 47], ⟨279, true, (151173/1000000)⟩⟩, ⟨.polynomial 66, [102, 17, 13, 100, 108, 24, 52], ⟨234, true, (18039/125000)⟩⟩, ⟨.polynomial 67, [63, 59, 98, 42, 26, 97, 79], ⟨157, true, (49271/500000)⟩⟩, ⟨.polynomial 68, [120, 5, 31, 111, 36, 48, 92], ⟨268, true, (20279/200000)⟩⟩, ⟨.polynomial 30, [22, 52, 103], ⟨13, true, (332763/1000000)⟩⟩, ⟨.polynomial 31, [23, 8, 43], ⟨37, true, (75861/250000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (75861/250000)⟩, ⟨13, true, (332763/1000000)⟩, ⟨268, true, (20279/200000)⟩, ⟨157, true, (49271/500000)⟩, ⟨234, true, (18039/125000)⟩, ⟨279, true, (151173/1000000)⟩, ⟨467, true, (132519/1000000)⟩, ⟨456, true, (196723/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨37, true, (75861/250000)⟩, ⟨13, true, (332763/1000000)⟩, ⟨268, true, (20279/200000)⟩, ⟨157, true, (49271/500000)⟩, ⟨234, true, (18039/125000)⟩, ⟨279, true, (151173/1000000)⟩, ⟨467, true, (132519/1000000)⟩, ⟨456, true, (196723/1000000)⟩, ⟨67, true, (46921/500000)⟩, ⟨356, true, (24327/125000)⟩, ⟨149, true, (24703/250000)⟩, ⟨358, true, (50573/500000)⟩, ⟨139, true, (7591/62500)⟩, ⟨129, true, (100957/1000000)⟩, ⟨578, true, (21063/125000)⟩, ⟨357, true, (39889/250000)⟩, ⟨138, true, (125961/1000000)⟩, ⟨38, true, (49499/500000)⟩, ⟨126, true, (150579/1000000)⟩, ⟨36, true, (105619/1000000)⟩, ⟨28, true, (27841/250000)⟩, ⟨569, true, (39137/125000)⟩, ⟨148, true, (10283/31250)⟩, ⟨237, true, (63943/200000)⟩, ⟨48, true, (340379/1000000)⟩, ⟨14, true, (329281/1000000)⟩, ⟨25, true, (315383/1000000)⟩, ⟨249, true, (69909/100000)⟩, ⟨124, true, (719701/1000000)⟩, ⟨58, true, (14399/20000)⟩, ⟨35, true, (703833/1000000)⟩, ⟨367, true, (103983/1000000)⟩, ⟨27, true, (129383/1000000)⟩, ⟨127, true, (25017/125000)⟩, ⟨167, true, (119851/1000000)⟩, ⟨17, true, (143281/1000000)⟩, ⟨378, true, (20159/200000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨16, true, (2096/15625)⟩, ⟨678, true, (1201/10000)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 25, 26, 28, 32, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 64, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [80, 8, 63], ⟨56, true, (139921/500000)⟩⟩, ⟨.polynomial 70, [9, 79, 41], ⟨78, true, (153471/500000)⟩⟩, ⟨.polynomial 34, [78, 77, 9], ⟨245, true, (382723/1000000)⟩⟩, ⟨.polynomial 35, [79, 76, 9], ⟨247, true, (318519/1000000)⟩⟩, ⟨.polynomial 71, [78, 37, 7], ⟨125, true, (195839/500000)⟩⟩, ⟨.polynomial 36, [78, 7, 45], ⟨278, true, (62899/200000)⟩⟩, ⟨.polynomial 37, [71, 12, 40], ⟨146, true, (34537/100000)⟩⟩, ⟨.polynomial 72, [10, 21, 69], ⟨158, true, (180023/500000)⟩⟩]
def state14 : List Endpoint := [⟨158, true, (180023/500000)⟩, ⟨146, true, (34537/100000)⟩, ⟨278, true, (62899/200000)⟩, ⟨125, true, (195839/500000)⟩, ⟨247, true, (318519/1000000)⟩, ⟨245, true, (382723/1000000)⟩, ⟨78, true, (153471/500000)⟩, ⟨56, true, (139921/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [69, 82, 88, 40, 28, 62], ⟨78, false, (610303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 8, 28, 88, 21, 73], ⟨169, true, (20417/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 25, 90, 10, 89, 22, 74], ⟨179, true, (96019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 80, 50, 30, 35, 82, 33], ⟨468, true, (82817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 81, 51, 31, 41, 23, 4], ⟨568, true, (114887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 82, 52, 32, 11, 49, 75], ⟨678, true, (124731/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 77, 22, 94, 38, 81, 2], ⟨478, true, (150303/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 78, 23, 95, 44, 2], ⟨578, true, (170063/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (170063/1000000)⟩, ⟨478, true, (150303/1000000)⟩, ⟨678, true, (124731/1000000)⟩, ⟨568, true, (114887/500000)⟩, ⟨468, true, (82817/500000)⟩, ⟨179, true, (96019/1000000)⟩, ⟨169, true, (20417/200000)⟩, ⟨78, false, (610303/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 3, 94, 15, 46, 33], ⟨36, true, (106287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 4, 95, 16, 77, 28], ⟨356, false, (471359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [72, 5, 96, 17, 71, 10], ⟨168, false, (394481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 5, 97, 27, 104, 42, 96], ⟨236, true, (127547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 89, 38, 0, 14, 56, 82], ⟨678, true, (125989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 90, 39, 1, 26, 89, 10], ⟨679, true, (5089/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [63, 53, 95, 2, 106, 23, 57], ⟨16, true, (141687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 30, 98, 99, 51, 18], ⟨126, true, (75667/500000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (75667/500000)⟩, ⟨16, true, (141687/1000000)⟩, ⟨679, true, (5089/50000)⟩, ⟨678, true, (125989/1000000)⟩, ⟨236, true, (127547/1000000)⟩, ⟨168, false, (394481/1000000)⟩, ⟨356, false, (471359/1000000)⟩, ⟨36, true, (106287/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 17, 0, 100, 101, 95, 40], ⟨368, true, (96497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 90, 58, 21, 29, 97], ⟨347, true, (194969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 91, 59, 22, 103, 97, 42], ⟨378, true, (52489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [76, 92, 60, 23, 54, 37], ⟨479, true, (22017/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [72, 0, 96, 2, 29, 53, 107], ⟨17, true, (151717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 1, 97, 3, 98, 22, 19], ⟨167, true, (61821/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 36, 95, 96, 94, 51], ⟨579, true, (62981/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 9, 3, 37, 59, 7, 44], ⟨127, true, (26321/125000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (26321/125000)⟩, ⟨579, true, (62981/500000)⟩, ⟨167, true, (61821/500000)⟩, ⟨17, true, (151717/1000000)⟩, ⟨479, true, (22017/200000)⟩, ⟨378, true, (52489/500000)⟩, ⟨347, true, (194969/1000000)⟩, ⟨368, true, (96497/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨127, true, (26321/125000)⟩, ⟨579, true, (62981/500000)⟩, ⟨167, true, (61821/500000)⟩, ⟨17, true, (151717/1000000)⟩, ⟨378, true, (52489/500000)⟩, ⟨368, true, (96497/1000000)⟩, ⟨16, true, (141687/1000000)⟩, ⟨679, true, (5089/50000)⟩, ⟨678, true, (125989/1000000)⟩, ⟨236, true, (127547/1000000)⟩, ⟨168, false, (394481/1000000)⟩, ⟨356, false, (471359/1000000)⟩, ⟨36, true, (106287/1000000)⟩, ⟨578, true, (170063/1000000)⟩, ⟨478, true, (150303/1000000)⟩, ⟨568, true, (114887/500000)⟩, ⟨468, true, (82817/500000)⟩, ⟨179, true, (96019/1000000)⟩, ⟨247, true, (318519/1000000)⟩, ⟨245, true, (382723/1000000)⟩, ⟨56, true, (139921/500000)⟩, ⟨157, true, (49271/500000)⟩, ⟨234, true, (18039/125000)⟩, ⟨279, true, (151173/1000000)⟩, ⟨467, true, (132519/1000000)⟩, ⟨67, true, (46921/500000)⟩, ⟨356, true, (24327/125000)⟩, ⟨149, true, (24703/250000)⟩, ⟨358, true, (50573/500000)⟩, ⟨38, true, (49499/500000)⟩, ⟨25, true, (315383/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 28, 29, 31, 35, 36, 37, 38, 40, 41, 42, 43, 49, 58, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [35, 2, 55, 21, 30, 76, 75], ⟨27, true, (27101/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 55, 14, 22, 27, 62, 6], ⟨367, true, (104983/1000000)⟩⟩, ⟨.polynomial 42, [0, 57], ⟨35, true, (704833/1000000)⟩⟩, ⟨.polynomial 43, [58, 11], ⟨58, true, (725839/1000000)⟩⟩, ⟨.polynomial 44, [69, 6], ⟨124, true, (180873/250000)⟩⟩, ⟨.polynomial 45, [70, 12], ⟨249, true, (70163/100000)⟩⟩, ⟨.polynomial 46, [5, 78, 72], ⟨25, true, (64301/200000)⟩⟩, ⟨.polynomial 47, [19, 13, 68], ⟨13, true, (170487/500000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (170487/500000)⟩, ⟨25, true, (64301/200000)⟩, ⟨249, true, (70163/100000)⟩, ⟨124, true, (180873/250000)⟩, ⟨58, true, (725839/1000000)⟩, ⟨35, true, (704833/1000000)⟩, ⟨367, true, (104983/1000000)⟩, ⟨27, true, (27101/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [20, 33, 6], ⟨37, true, (38139/125000)⟩⟩, ⟨.polynomial 49, [82, 12, 66], ⟨14, true, (337717/1000000)⟩⟩, ⟨.polynomial 50, [84, 80, 26], ⟨48, true, (175817/500000)⟩⟩, ⟨.polynomial 51, [20, 78, 37], ⟨235, true, (415163/1000000)⟩⟩, ⟨.polynomial 53, [21, 77, 10], ⟨237, true, (32553/100000)⟩⟩, ⟨.polynomial 54, [79, 13, 34], ⟨125, true, (40211/100000)⟩⟩, ⟨.polynomial 55, [80, 37, 15], ⟨259, true, (74027/200000)⟩⟩, ⟨.polynomial 56, [72, 39, 17], ⟨146, true, (349161/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (349161/1000000)⟩, ⟨259, true, (74027/200000)⟩, ⟨125, true, (40211/100000)⟩, ⟨237, true, (32553/100000)⟩, ⟨235, true, (415163/1000000)⟩, ⟨48, true, (175817/500000)⟩, ⟨14, true, (337717/1000000)⟩, ⟨37, true, (38139/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [73, 30, 70], ⟨148, true, (336303/1000000)⟩⟩, ⟨.polynomial 58, [38, 72, 19], ⟨156, true, (19699/62500)⟩⟩, ⟨.polynomial 59, [73, 19, 25], ⟨569, true, (160371/500000)⟩⟩, ⟨.polynomial 60, [96, 15, 12, 48, 71], ⟨28, true, (7083/62500)⟩⟩, ⟨.polynomial 3, [17, 90, 49, 40, 66], ⟨36, true, (106393/1000000)⟩⟩, ⟨.polynomial 4, [16, 88, 89, 7, 63], ⟨126, true, (153271/1000000)⟩⟩, ⟨.polynomial 5, [90, 7, 16, 89, 64], ⟨269, true, (7297/50000)⟩⟩, ⟨.polynomial 6, [100, 51, 20, 92, 67], ⟨38, true, (12443/125000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (12443/125000)⟩, ⟨269, true, (7297/50000)⟩, ⟨126, true, (153271/1000000)⟩, ⟨36, true, (106393/1000000)⟩, ⟨28, true, (7083/62500)⟩, ⟨569, true, (160371/500000)⟩, ⟨156, true, (19699/62500)⟩, ⟨148, true, (336303/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [86, 29, 52, 85, 35], ⟨138, true, (64251/500000)⟩⟩, ⟨.polynomial 62, [47, 8, 20, 88, 62], ⟨248, true, (132137/1000000)⟩⟩, ⟨.polynomial 10, [23, 81, 98, 52, 73], ⟨357, true, (8053/50000)⟩⟩, ⟨.polynomial 63, [99, 42, 23, 82, 74], ⟨578, true, (171117/1000000)⟩⟩, ⟨.polynomial 11, [104, 55, 99, 23, 78], ⟨129, true, (101561/1000000)⟩⟩, ⟨.polynomial 12, [21, 85, 100, 91, 77], ⟨139, true, (3069/25000)⟩⟩, ⟨.polynomial 14, [6, 89, 26, 93, 79], ⟨358, true, (101941/1000000)⟩⟩, ⟨.polynomial 15, [25, 87, 2, 89, 69], ⟨149, true, (62/625)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (62/625)⟩, ⟨358, true, (101941/1000000)⟩, ⟨139, true, (3069/25000)⟩, ⟨129, true, (101561/1000000)⟩, ⟨578, true, (171117/1000000)⟩, ⟨357, true, (8053/50000)⟩, ⟨248, true, (132137/1000000)⟩, ⟨138, true, (64251/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 16, [94, 102, 14, 8, 93, 28, 77], ⟨356, true, (196799/1000000)⟩⟩, ⟨.polynomial 17, [50, 55, 93, 28, 3, 51, 73], ⟨137, true, (68593/500000)⟩⟩, ⟨.polynomial 64, [13, 100, 32, 27, 25, 101, 78], ⟨67, true, (2989/31250)⟩⟩, ⟨.polynomial 20, [55, 10, 105, 97, 31, 96, 86], ⟨568, true, (115739/500000)⟩⟩, ⟨.polynomial 21, [55, 97, 103, 100, 104, 98, 79], ⟨456, true, (99153/500000)⟩⟩, ⟨.polynomial 22, [105, 3, 102, 101, 55, 98, 80], ⟨467, true, (133877/1000000)⟩⟩, ⟨.polynomial 65, [103, 6, 45, 33, 15, 95, 70], ⟨279, true, (31059/200000)⟩⟩, ⟨.polynomial 66, [102, 17, 13, 100, 108, 23, 49], ⟨234, true, (149601/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (149601/1000000)⟩, ⟨279, true, (31059/200000)⟩, ⟨467, true, (133877/1000000)⟩, ⟨456, true, (99153/500000)⟩, ⟨568, true, (115739/500000)⟩, ⟨67, true, (2989/31250)⟩, ⟨137, true, (68593/500000)⟩, ⟨356, true, (196799/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [59, 57, 98, 40, 25, 97, 80], ⟨157, true, (51771/500000)⟩⟩, ⟨.polynomial 68, [118, 5, 29, 111, 34, 46, 93], ⟨268, true, (104007/1000000)⟩⟩, ⟨.polynomial 30, [21, 48, 103], ⟨13, true, (8527/25000)⟩⟩, ⟨.polynomial 31, [22, 8, 41], ⟨37, true, (19189/62500)⟩⟩, ⟨.polynomial 69, [116, 9, 99], ⟨56, true, (17603/62500)⟩⟩, ⟨.polynomial 70, [10, 115, 53], ⟨78, true, (314637/1000000)⟩⟩, ⟨.polynomial 34, [114, 113, 9], ⟨245, true, (192153/500000)⟩⟩, ⟨.polynomial 35, [115, 112, 9], ⟨247, true, (319877/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (319877/1000000)⟩, ⟨245, true, (192153/500000)⟩, ⟨78, true, (314637/1000000)⟩, ⟨56, true, (17603/62500)⟩, ⟨37, true, (19189/62500)⟩, ⟨13, true, (8527/25000)⟩, ⟨268, true, (104007/1000000)⟩, ⟨157, true, (51771/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨247, true, (319877/1000000)⟩, ⟨245, true, (192153/500000)⟩, ⟨78, true, (314637/1000000)⟩, ⟨56, true, (17603/62500)⟩, ⟨37, true, (19189/62500)⟩, ⟨13, true, (8527/25000)⟩, ⟨268, true, (104007/1000000)⟩, ⟨157, true, (51771/500000)⟩, ⟨234, true, (149601/1000000)⟩, ⟨279, true, (31059/200000)⟩, ⟨467, true, (133877/1000000)⟩, ⟨456, true, (99153/500000)⟩, ⟨67, true, (2989/31250)⟩, ⟨356, true, (196799/1000000)⟩, ⟨149, true, (62/625)⟩, ⟨358, true, (101941/1000000)⟩, ⟨139, true, (3069/25000)⟩, ⟨129, true, (101561/1000000)⟩, ⟨578, true, (171117/1000000)⟩, ⟨357, true, (8053/50000)⟩, ⟨138, true, (64251/500000)⟩, ⟨38, true, (12443/125000)⟩, ⟨126, true, (153271/1000000)⟩, ⟨36, true, (106393/1000000)⟩, ⟨28, true, (7083/62500)⟩, ⟨569, true, (160371/500000)⟩, ⟨148, true, (336303/1000000)⟩, ⟨237, true, (32553/100000)⟩, ⟨48, true, (175817/500000)⟩, ⟨14, true, (337717/1000000)⟩, ⟨25, true, (64301/200000)⟩, ⟨249, true, (70163/100000)⟩, ⟨124, true, (180873/250000)⟩, ⟨58, true, (725839/1000000)⟩, ⟨35, true, (704833/1000000)⟩, ⟨367, true, (104983/1000000)⟩, ⟨27, true, (27101/200000)⟩, ⟨127, true, (26321/125000)⟩, ⟨167, true, (61821/500000)⟩, ⟨17, true, (151717/1000000)⟩, ⟨378, true, (52489/500000)⟩, ⟨16, true, (141687/1000000)⟩, ⟨678, true, (125989/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 31, 35, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 56, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [78, 37, 7], ⟨125, true, (40711/100000)⟩⟩, ⟨.polynomial 36, [78, 7, 43], ⟨278, true, (80749/250000)⟩⟩, ⟨.polynomial 37, [71, 12, 40], ⟨146, true, (350519/1000000)⟩⟩, ⟨.polynomial 72, [10, 21, 69], ⟨158, true, (367659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [69, 82, 88, 40, 28, 62], ⟨78, false, (305011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 18, 8, 28, 88, 21, 73], ⟨169, true, (51281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 25, 90, 10, 89, 22, 74], ⟨179, true, (96157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [70, 80, 48, 30, 35, 82, 33], ⟨468, true, (33733/200000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (33733/200000)⟩, ⟨179, true, (96157/1000000)⟩, ⟨169, true, (51281/500000)⟩, ⟨78, false, (305011/500000)⟩, ⟨158, true, (367659/1000000)⟩, ⟨146, true, (350519/1000000)⟩, ⟨278, true, (80749/250000)⟩, ⟨125, true, (40711/100000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [71, 81, 49, 31, 41, 23, 4], ⟨568, true, (23269/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 82, 50, 32, 11, 49, 75], ⟨678, true, (63401/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 77, 22, 94, 38, 81, 2], ⟨478, true, (152861/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 78, 23, 95, 44, 2], ⟨578, true, (171639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 3, 94, 15, 46, 33], ⟨36, true, (26693/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 4, 95, 16, 77, 28], ⟨356, false, (469089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [72, 5, 96, 17, 71, 10], ⟨168, false, (196061/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 5, 97, 27, 104, 42, 96], ⟨236, true, (2569/20000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (2569/20000)⟩, ⟨168, false, (196061/500000)⟩, ⟨356, false, (469089/1000000)⟩, ⟨36, true, (26693/250000)⟩, ⟨578, true, (171639/1000000)⟩, ⟨478, true, (152861/1000000)⟩, ⟨678, true, (63401/500000)⟩, ⟨568, true, (23269/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 89, 38, 0, 14, 56, 82], ⟨678, true, (12819/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 90, 39, 1, 26, 89, 10], ⟨679, true, (12799/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [63, 53, 95, 2, 106, 23, 57], ⟨16, true, (144913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 30, 98, 99, 51, 18], ⟨126, true, (4811/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 17, 0, 100, 101, 95, 40], ⟨368, true, (48383/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 90, 58, 21, 29, 97], ⟨347, true, (196297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 91, 59, 22, 103, 97, 42], ⟨378, true, (26489/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [76, 92, 60, 23, 54, 37], ⟨479, true, (110649/1000000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (110649/1000000)⟩, ⟨378, true, (26489/250000)⟩, ⟨347, true, (196297/1000000)⟩, ⟨368, true, (48383/500000)⟩, ⟨126, true, (4811/31250)⟩, ⟨16, true, (144913/1000000)⟩, ⟨679, true, (12799/125000)⟩, ⟨678, true, (12819/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [72, 0, 96, 2, 29, 53, 107], ⟨17, true, (153951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 1, 97, 3, 98, 22, 19], ⟨167, true, (1943/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [70, 0, 36, 95, 96, 94, 51], ⟨579, true, (127107/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [70, 9, 3, 37, 59, 7, 44], ⟨127, true, (106351/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [75, 2, 95, 35, 58, 116, 115], ⟨27, true, (68463/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 95, 17, 36, 42, 102, 8], ⟨367, true, (105287/1000000)⟩⟩, ⟨.polynomial 42, [0, 97], ⟨35, true, (705137/1000000)⟩⟩, ⟨.polynomial 43, [98, 14], ⟨58, true, (18201/25000)⟩⟩]
def state27 : List Endpoint := [⟨58, true, (18201/25000)⟩, ⟨35, true, (705137/1000000)⟩, ⟨367, true, (105287/1000000)⟩, ⟨27, true, (68463/500000)⟩, ⟨127, true, (106351/500000)⟩, ⟨579, true, (127107/1000000)⟩, ⟨167, true, (1943/15625)⟩, ⟨17, true, (153951/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨58, true, (18201/25000)⟩, ⟨35, true, (705137/1000000)⟩, ⟨367, true, (105287/1000000)⟩, ⟨27, true, (68463/500000)⟩, ⟨127, true, (106351/500000)⟩, ⟨579, true, (127107/1000000)⟩, ⟨167, true, (1943/15625)⟩, ⟨17, true, (153951/1000000)⟩, ⟨378, true, (26489/250000)⟩, ⟨368, true, (48383/500000)⟩, ⟨16, true, (144913/1000000)⟩, ⟨679, true, (12799/125000)⟩, ⟨678, true, (12819/100000)⟩, ⟨236, true, (2569/20000)⟩, ⟨168, false, (196061/500000)⟩, ⟨356, false, (469089/1000000)⟩, ⟨36, true, (26693/250000)⟩, ⟨478, true, (152861/1000000)⟩, ⟨568, true, (23269/100000)⟩, ⟨468, true, (33733/200000)⟩, ⟨179, true, (96157/1000000)⟩, ⟨247, true, (319877/1000000)⟩, ⟨245, true, (192153/500000)⟩, ⟨56, true, (17603/62500)⟩, ⟨157, true, (51771/500000)⟩, ⟨234, true, (149601/1000000)⟩, ⟨279, true, (31059/200000)⟩, ⟨467, true, (133877/1000000)⟩, ⟨67, true, (2989/31250)⟩, ⟨356, true, (196799/1000000)⟩, ⟨149, true, (62/625)⟩, ⟨358, true, (101941/1000000)⟩, ⟨38, true, (12443/125000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 32, 33, 35, 39, 40, 41, 42, 44, 45, 46, 47, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [67, 6], ⟨124, true, (362101/500000)⟩⟩, ⟨.polynomial 45, [68, 12], ⟨249, true, (351121/500000)⟩⟩, ⟨.polynomial 46, [5, 76, 70], ⟨25, true, (161463/500000)⟩⟩, ⟨.polynomial 47, [19, 13, 66], ⟨13, true, (68937/200000)⟩⟩, ⟨.polynomial 48, [20, 32, 6], ⟨37, true, (307707/1000000)⟩⟩, ⟨.polynomial 49, [80, 12, 64], ⟨14, true, (339951/1000000)⟩⟩, ⟨.polynomial 50, [82, 78, 25], ⟨48, true, (70933/200000)⟩⟩, ⟨.polynomial 51, [20, 76, 36], ⟨235, true, (418249/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (418249/1000000)⟩, ⟨48, true, (70933/200000)⟩, ⟨14, true, (339951/1000000)⟩, ⟨37, true, (307707/1000000)⟩, ⟨13, true, (68937/200000)⟩, ⟨25, true, (161463/500000)⟩, ⟨249, true, (351121/500000)⟩, ⟨124, true, (362101/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [21, 75, 10], ⟨237, true, (326737/1000000)⟩⟩, ⟨.polynomial 54, [77, 13, 33], ⟨125, true, (102311/250000)⟩⟩, ⟨.polynomial 55, [78, 36, 15], ⟨259, true, (187701/500000)⟩⟩, ⟨.polynomial 56, [70, 38, 17], ⟨146, true, (351229/1000000)⟩⟩, ⟨.polynomial 57, [71, 29, 68], ⟨148, true, (338861/1000000)⟩⟩, ⟨.polynomial 58, [37, 70, 19], ⟨156, true, (160447/500000)⟩⟩, ⟨.polynomial 59, [71, 19, 25], ⟨569, true, (322499/1000000)⟩⟩, ⟨.polynomial 60, [94, 15, 12, 47, 69], ⟨28, true, (113923/1000000)⟩⟩]
def state29 : List Endpoint := [⟨28, true, (113923/1000000)⟩, ⟨569, true, (322499/1000000)⟩, ⟨156, true, (160447/500000)⟩, ⟨148, true, (338861/1000000)⟩, ⟨146, true, (351229/1000000)⟩, ⟨259, true, (187701/500000)⟩, ⟨125, true, (102311/250000)⟩, ⟨237, true, (326737/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 3, [17, 88, 48, 39, 64], ⟨36, true, (21361/200000)⟩⟩, ⟨.polynomial 4, [16, 86, 87, 7, 61], ⟨126, true, (154339/1000000)⟩⟩, ⟨.polynomial 5, [88, 7, 16, 87, 62], ⟨269, true, (7337/50000)⟩⟩, ⟨.polynomial 6, [98, 50, 20, 90, 65], ⟨38, true, (623/6250)⟩⟩, ⟨.polynomial 9, [84, 29, 51, 83, 35], ⟨138, true, (25917/200000)⟩⟩, ⟨.polynomial 62, [46, 8, 20, 86, 60], ⟨248, true, (67339/500000)⟩⟩, ⟨.polynomial 10, [23, 79, 96, 51, 71], ⟨357, true, (32301/200000)⟩⟩, ⟨.polynomial 63, [97, 41, 23, 80, 72], ⟨578, true, (172033/1000000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (172033/1000000)⟩, ⟨357, true, (32301/200000)⟩, ⟨248, true, (67339/500000)⟩, ⟨138, true, (25917/200000)⟩, ⟨38, true, (623/6250)⟩, ⟨269, true, (7337/50000)⟩, ⟨126, true, (154339/1000000)⟩, ⟨36, true, (21361/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [102, 54, 97, 23, 76], ⟨129, true, (1589/15625)⟩⟩, ⟨.polynomial 12, [21, 83, 98, 89, 75], ⟨139, true, (123283/1000000)⟩⟩, ⟨.polynomial 14, [6, 87, 26, 91, 77], ⟨358, true, (102229/1000000)⟩⟩, ⟨.polynomial 15, [25, 85, 2, 87, 67], ⟨149, true, (24823/250000)⟩⟩, ⟨.polynomial 16, [92, 100, 14, 8, 91, 28, 75], ⟨356, true, (49471/250000)⟩⟩, ⟨.polynomial 17, [49, 54, 91, 28, 3, 50, 71], ⟨137, true, (27649/200000)⟩⟩, ⟨.polynomial 64, [13, 98, 32, 27, 25, 99, 76], ⟨67, true, (24087/250000)⟩⟩, ⟨.polynomial 21, [53, 94, 100, 97, 101, 95, 76], ⟨456, true, (198529/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (198529/1000000)⟩, ⟨67, true, (24087/250000)⟩, ⟨137, true, (27649/200000)⟩, ⟨356, true, (49471/250000)⟩, ⟨149, true, (24823/250000)⟩, ⟨358, true, (102229/1000000)⟩, ⟨139, true, (123283/1000000)⟩, ⟨129, true, (1589/15625)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [102, 2, 99, 98, 53, 95, 77], ⟨467, true, (67109/500000)⟩⟩, ⟨.polynomial 65, [100, 5, 44, 32, 14, 92, 67], ⟨279, true, (156259/1000000)⟩⟩, ⟨.polynomial 66, [99, 16, 12, 97, 105, 22, 48], ⟨234, true, (151847/1000000)⟩⟩, ⟨.polynomial 67, [57, 55, 95, 39, 24, 94, 77], ⟨157, true, (104561/1000000)⟩⟩, ⟨.polynomial 68, [115, 54, 28, 108, 33, 45, 90], ⟨268, true, (104719/1000000)⟩⟩, ⟨.polynomial 30, [20, 47, 100], ⟨13, true, (172359/500000)⟩⟩, ⟨.polynomial 31, [21, 7, 40], ⟨37, true, (7711/25000)⟩⟩, ⟨.polynomial 69, [113, 8, 96], ⟨56, true, (70587/250000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (70587/250000)⟩, ⟨37, true, (7711/25000)⟩, ⟨13, true, (172359/500000)⟩, ⟨268, true, (104719/1000000)⟩, ⟨157, true, (104561/1000000)⟩, ⟨234, true, (151847/1000000)⟩, ⟨279, true, (156259/1000000)⟩, ⟨467, true, (67109/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨56, true, (70587/250000)⟩, ⟨37, true, (7711/25000)⟩, ⟨13, true, (172359/500000)⟩, ⟨268, true, (104719/1000000)⟩, ⟨157, true, (104561/1000000)⟩, ⟨234, true, (151847/1000000)⟩, ⟨279, true, (156259/1000000)⟩, ⟨467, true, (67109/500000)⟩, ⟨456, true, (198529/1000000)⟩, ⟨67, true, (24087/250000)⟩, ⟨356, true, (49471/250000)⟩, ⟨149, true, (24823/250000)⟩, ⟨358, true, (102229/1000000)⟩, ⟨139, true, (123283/1000000)⟩, ⟨129, true, (1589/15625)⟩, ⟨578, true, (172033/1000000)⟩, ⟨357, true, (32301/200000)⟩, ⟨138, true, (25917/200000)⟩, ⟨38, true, (623/6250)⟩, ⟨126, true, (154339/1000000)⟩, ⟨36, true, (21361/200000)⟩, ⟨28, true, (113923/1000000)⟩, ⟨569, true, (322499/1000000)⟩, ⟨148, true, (338861/1000000)⟩, ⟨237, true, (326737/1000000)⟩, ⟨48, true, (70933/200000)⟩, ⟨14, true, (339951/1000000)⟩, ⟨25, true, (161463/500000)⟩, ⟨249, true, (351121/500000)⟩, ⟨124, true, (362101/500000)⟩, ⟨58, true, (18201/25000)⟩, ⟨35, true, (705137/1000000)⟩, ⟨367, true, (105287/1000000)⟩, ⟨27, true, (68463/500000)⟩, ⟨127, true, (106351/500000)⟩, ⟨167, true, (1943/15625)⟩, ⟨17, true, (153951/1000000)⟩, ⟨378, true, (26489/250000)⟩, ⟨16, true, (144913/1000000)⟩, ⟨678, true, (12819/100000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 31, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [77, 76, 8], ⟨245, true, (384529/1000000)⟩⟩, ⟨.polynomial 35, [78, 75, 8], ⟨247, true, (160109/500000)⟩⟩, ⟨.polynomial 71, [77, 36, 6], ⟨125, true, (410263/1000000)⟩⟩, ⟨.polynomial 36, [77, 6, 42], ⟨278, true, (325909/1000000)⟩⟩, ⟨.polynomial 37, [70, 11, 39], ⟨146, true, (35157/100000)⟩⟩, ⟨.polynomial 72, [9, 20, 68], ⟨158, true, (184797/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 81, 87, 39, 27, 61], ⟨78, false, (609937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 17, 7, 27, 87, 20, 72], ⟨169, true, (20551/200000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (20551/200000)⟩, ⟨78, false, (609937/1000000)⟩, ⟨158, true, (184797/500000)⟩, ⟨146, true, (35157/100000)⟩, ⟨278, true, (325909/1000000)⟩, ⟨125, true, (410263/1000000)⟩, ⟨247, true, (160109/500000)⟩, ⟨245, true, (384529/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 24, 89, 9, 88, 21, 73], ⟨179, true, (96213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 79, 47, 29, 34, 81, 32], ⟨468, true, (84829/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 80, 48, 30, 40, 22, 4], ⟨568, true, (2921/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 75, 20, 92, 36, 79, 1], ⟨478, true, (76791/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 76, 21, 93, 42, 1], ⟨578, true, (172211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 2, 92, 13, 44, 31], ⟨36, true, (6683/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 3, 93, 14, 75, 26], ⟨356, false, (93643/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 4, 94, 15, 69, 9], ⟨168, false, (78263/200000)⟩⟩]
def state34 : List Endpoint := [⟨168, false, (78263/200000)⟩, ⟨356, false, (93643/200000)⟩, ⟨36, true, (6683/62500)⟩, ⟨578, true, (172211/1000000)⟩, ⟨478, true, (76791/500000)⟩, ⟨568, true, (2921/12500)⟩, ⟨468, true, (84829/500000)⟩, ⟨179, true, (96213/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 55, 95, 25, 102, 40, 94], ⟨236, true, (64319/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 87, 36, 0, 13, 54, 80], ⟨678, true, (128849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 88, 37, 1, 24, 87, 9], ⟨679, true, (5127/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 51, 93, 2, 104, 21, 55], ⟨16, true, (145993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 28, 96, 97, 49, 17], ⟨126, true, (77239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 16, 0, 98, 99, 93, 38], ⟨368, true, (96881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 88, 56, 20, 27, 95], ⟨347, true, (196727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 89, 57, 21, 101, 95, 40], ⟨378, true, (21273/200000)⟩⟩]
def state35 : List Endpoint := [⟨378, true, (21273/200000)⟩, ⟨347, true, (196727/1000000)⟩, ⟨368, true, (96881/1000000)⟩, ⟨126, true, (77239/500000)⟩, ⟨16, true, (145993/1000000)⟩, ⟨679, true, (5127/50000)⟩, ⟨678, true, (128849/1000000)⟩, ⟨236, true, (64319/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 90, 58, 22, 52, 35], ⟨479, true, (55393/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 94, 2, 27, 51, 105], ⟨17, true, (154733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 95, 3, 96, 21, 18], ⟨167, true, (124521/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 34, 93, 94, 92, 49], ⟨579, true, (12737/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 9, 3, 35, 57, 7, 42], ⟨127, true, (213159/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [73, 2, 93, 33, 56, 114, 113], ⟨27, true, (137259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 93, 17, 34, 40, 100, 8], ⟨367, true, (10543/100000)⟩⟩, ⟨.polynomial 42, [0, 95], ⟨35, true, (2204/3125)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (2204/3125)⟩, ⟨367, true, (10543/100000)⟩, ⟨27, true, (137259/1000000)⟩, ⟨127, true, (213159/1000000)⟩, ⟨579, true, (12737/100000)⟩, ⟨167, true, (124521/1000000)⟩, ⟨17, true, (154733/1000000)⟩, ⟨479, true, (55393/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨35, true, (2204/3125)⟩, ⟨367, true, (10543/100000)⟩, ⟨27, true, (137259/1000000)⟩, ⟨127, true, (213159/1000000)⟩, ⟨579, true, (12737/100000)⟩, ⟨167, true, (124521/1000000)⟩, ⟨17, true, (154733/1000000)⟩, ⟨378, true, (21273/200000)⟩, ⟨368, true, (96881/1000000)⟩, ⟨16, true, (145993/1000000)⟩, ⟨679, true, (5127/50000)⟩, ⟨678, true, (128849/1000000)⟩, ⟨236, true, (64319/500000)⟩, ⟨168, false, (78263/200000)⟩, ⟨356, false, (93643/200000)⟩, ⟨36, true, (6683/62500)⟩, ⟨478, true, (76791/500000)⟩, ⟨568, true, (2921/12500)⟩, ⟨468, true, (84829/500000)⟩, ⟨179, true, (96213/1000000)⟩, ⟨247, true, (160109/500000)⟩, ⟨245, true, (384529/1000000)⟩, ⟨56, true, (70587/250000)⟩, ⟨157, true, (104561/1000000)⟩, ⟨234, true, (151847/1000000)⟩, ⟨279, true, (156259/1000000)⟩, ⟨467, true, (67109/500000)⟩, ⟨67, true, (24087/250000)⟩, ⟨356, true, (49471/250000)⟩, ⟨149, true, (24823/250000)⟩, ⟨358, true, (102229/1000000)⟩, ⟨38, true, (623/6250)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 30, 31, 32, 36, 37, 38, 39, 41, 42, 43, 44, 50, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [56, 11], ⟨58, true, (728699/1000000)⟩⟩, ⟨.polynomial 44, [67, 6], ⟨124, true, (724371/1000000)⟩⟩, ⟨.polynomial 45, [68, 12], ⟨249, true, (70239/100000)⟩⟩, ⟨.polynomial 46, [5, 76, 70], ⟨25, true, (323259/1000000)⟩⟩, ⟨.polynomial 47, [19, 13, 66], ⟨13, true, (345921/1000000)⟩⟩, ⟨.polynomial 49, [79, 11, 63], ⟨14, true, (340733/1000000)⟩⟩, ⟨.polynomial 50, [81, 77, 24], ⟨48, true, (177829/500000)⟩⟩, ⟨.polynomial 73, [34, 78, 18], ⟨78, true, (318197/1000000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (318197/1000000)⟩, ⟨48, true, (177829/500000)⟩, ⟨14, true, (340733/1000000)⟩, ⟨13, true, (345921/1000000)⟩, ⟨25, true, (323259/1000000)⟩, ⟨249, true, (70239/100000)⟩, ⟨124, true, (724371/1000000)⟩, ⟨58, true, (728699/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [20, 76, 36], ⟨235, true, (209761/500000)⟩⟩, ⟨.polynomial 53, [21, 75, 10], ⟨237, true, (81767/250000)⟩⟩, ⟨.polynomial 54, [77, 13, 33], ⟨125, true, (2567/6250)⟩⟩, ⟨.polynomial 55, [78, 36, 15], ⟨259, true, (376629/1000000)⟩⟩, ⟨.polynomial 56, [70, 38, 17], ⟨146, true, (351739/1000000)⟩⟩, ⟨.polynomial 57, [71, 29, 68], ⟨148, true, (169791/500000)⟩⟩, ⟨.polynomial 58, [37, 70, 19], ⟨156, true, (161041/500000)⟩⟩, ⟨.polynomial 59, [71, 19, 25], ⟨569, true, (32291/100000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (32291/100000)⟩, ⟨156, true, (161041/500000)⟩, ⟨148, true, (169791/500000)⟩, ⟨146, true, (351739/1000000)⟩, ⟨259, true, (376629/1000000)⟩, ⟨125, true, (2567/6250)⟩, ⟨237, true, (81767/250000)⟩, ⟨235, true, (209761/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [94, 15, 12, 47, 69], ⟨28, true, (114081/1000000)⟩⟩, ⟨.polynomial 3, [17, 88, 48, 39, 64], ⟨36, true, (106943/1000000)⟩⟩, ⟨.polynomial 4, [16, 86, 87, 7, 61], ⟨126, true, (154563/1000000)⟩⟩, ⟨.polynomial 5, [88, 7, 16, 87, 62], ⟨269, true, (9183/62500)⟩⟩, ⟨.polynomial 6, [98, 50, 20, 90, 65], ⟨38, true, (99733/1000000)⟩⟩, ⟨.polynomial 9, [84, 29, 51, 83, 35], ⟨138, true, (26003/200000)⟩⟩, ⟨.polynomial 62, [46, 8, 20, 86, 60], ⟨248, true, (135689/1000000)⟩⟩, ⟨.polynomial 10, [23, 79, 96, 51, 71], ⟨357, true, (6469/40000)⟩⟩]
def state39 : List Endpoint := [⟨357, true, (6469/40000)⟩, ⟨248, true, (135689/1000000)⟩, ⟨138, true, (26003/200000)⟩, ⟨38, true, (99733/1000000)⟩, ⟨269, true, (9183/62500)⟩, ⟨126, true, (154563/1000000)⟩, ⟨36, true, (106943/1000000)⟩, ⟨28, true, (114081/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [97, 41, 23, 80, 72], ⟨578, true, (172329/1000000)⟩⟩, ⟨.polynomial 11, [102, 54, 97, 23, 76], ⟨129, true, (3179/31250)⟩⟩, ⟨.polynomial 12, [21, 83, 98, 89, 75], ⟨139, true, (123457/1000000)⟩⟩, ⟨.polynomial 14, [6, 87, 26, 91, 77], ⟨358, true, (102317/1000000)⟩⟩, ⟨.polynomial 15, [25, 85, 2, 87, 67], ⟨149, true, (49657/500000)⟩⟩, ⟨.polynomial 16, [92, 100, 14, 8, 91, 28, 75], ⟨356, true, (39629/200000)⟩⟩, ⟨.polynomial 17, [49, 54, 91, 28, 3, 50, 71], ⟨137, true, (138631/1000000)⟩⟩, ⟨.polynomial 74, [42, 27, 23, 99, 102, 98, 71], ⟨67, true, (1933/20000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (1933/20000)⟩, ⟨137, true, (138631/1000000)⟩, ⟨356, true, (39629/200000)⟩, ⟨149, true, (49657/500000)⟩, ⟨358, true, (102317/1000000)⟩, ⟨139, true, (123457/1000000)⟩, ⟨129, true, (3179/31250)⟩, ⟨578, true, (172329/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 21, [53, 94, 100, 97, 101, 95, 76], ⟨456, true, (198561/1000000)⟩⟩, ⟨.polynomial 22, [102, 2, 99, 98, 53, 95, 77], ⟨467, true, (1679/12500)⟩⟩, ⟨.polynomial 65, [100, 5, 44, 32, 14, 92, 67], ⟨279, true, (156491/1000000)⟩⟩, ⟨.polynomial 66, [99, 16, 12, 97, 105, 22, 48], ⟨234, true, (6103/40000)⟩⟩, ⟨.polynomial 67, [57, 55, 95, 39, 24, 94, 77], ⟨157, true, (104789/1000000)⟩⟩, ⟨.polynomial 68, [115, 54, 28, 108, 33, 45, 90], ⟨268, true, (52519/500000)⟩⟩, ⟨.polynomial 30, [20, 47, 100], ⟨13, true, (21621/62500)⟩⟩, ⟨.polynomial 31, [21, 7, 40], ⟨37, true, (309023/1000000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (309023/1000000)⟩, ⟨13, true, (21621/62500)⟩, ⟨268, true, (52519/500000)⟩, ⟨157, true, (104789/1000000)⟩, ⟨234, true, (6103/40000)⟩, ⟨279, true, (156491/1000000)⟩, ⟨467, true, (1679/12500)⟩, ⟨456, true, (198561/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨37, true, (309023/1000000)⟩, ⟨13, true, (21621/62500)⟩, ⟨268, true, (52519/500000)⟩, ⟨157, true, (104789/1000000)⟩, ⟨234, true, (6103/40000)⟩, ⟨279, true, (156491/1000000)⟩, ⟨467, true, (1679/12500)⟩, ⟨456, true, (198561/1000000)⟩, ⟨67, true, (1933/20000)⟩, ⟨356, true, (39629/200000)⟩, ⟨149, true, (49657/500000)⟩, ⟨358, true, (102317/1000000)⟩, ⟨139, true, (123457/1000000)⟩, ⟨129, true, (3179/31250)⟩, ⟨578, true, (172329/1000000)⟩, ⟨357, true, (6469/40000)⟩, ⟨138, true, (26003/200000)⟩, ⟨38, true, (99733/1000000)⟩, ⟨126, true, (154563/1000000)⟩, ⟨36, true, (106943/1000000)⟩, ⟨28, true, (114081/1000000)⟩, ⟨569, true, (32291/100000)⟩, ⟨148, true, (169791/500000)⟩, ⟨237, true, (81767/250000)⟩, ⟨48, true, (177829/500000)⟩, ⟨14, true, (340733/1000000)⟩, ⟨25, true, (323259/1000000)⟩, ⟨249, true, (70239/100000)⟩, ⟨124, true, (724371/1000000)⟩, ⟨58, true, (728699/1000000)⟩, ⟨35, true, (2204/3125)⟩, ⟨367, true, (10543/100000)⟩, ⟨27, true, (137259/1000000)⟩, ⟨127, true, (213159/1000000)⟩, ⟨167, true, (124521/1000000)⟩, ⟨17, true, (154733/1000000)⟩, ⟨378, true, (21273/200000)⟩, ⟨16, true, (145993/1000000)⟩, ⟨678, true, (128849/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 30, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [80, 8, 63], ⟨56, true, (5653/20000)⟩⟩, ⟨.polynomial 34, [77, 76, 8], ⟨245, true, (384561/1000000)⟩⟩, ⟨.polynomial 35, [78, 75, 8], ⟨247, true, (1001/3125)⟩⟩, ⟨.polynomial 71, [77, 36, 6], ⟨125, true, (102737/250000)⟩⟩, ⟨.polynomial 36, [77, 6, 42], ⟨278, true, (326887/1000000)⟩⟩, ⟨.polynomial 37, [70, 11, 39], ⟨146, true, (351841/1000000)⟩⟩, ⟨.polynomial 72, [9, 20, 68], ⟨158, true, (185059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 81, 87, 39, 27, 61], ⟨78, false, (121983/200000)⟩⟩]
def state42 : List Endpoint := [⟨78, false, (121983/200000)⟩, ⟨158, true, (185059/500000)⟩, ⟨146, true, (351841/1000000)⟩, ⟨278, true, (326887/1000000)⟩, ⟨125, true, (102737/250000)⟩, ⟨247, true, (1001/3125)⟩, ⟨245, true, (384561/1000000)⟩, ⟨56, true, (5653/20000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 17, 7, 27, 87, 20, 72], ⟨169, true, (102821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 24, 89, 9, 88, 21, 73], ⟨179, true, (96231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 79, 47, 29, 34, 81, 32], ⟨468, true, (84983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 80, 48, 30, 40, 22, 4], ⟨568, true, (9359/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 75, 20, 92, 36, 79, 1], ⟨478, true, (30763/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 76, 21, 93, 42, 1], ⟨578, true, (86191/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 2, 92, 13, 44, 31], ⟨36, true, (21399/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 3, 93, 14, 75, 26], ⟨356, false, (9357/20000)⟩⟩]
def state43 : List Endpoint := [⟨356, false, (9357/20000)⟩, ⟨36, true, (21399/200000)⟩, ⟨578, true, (86191/500000)⟩, ⟨478, true, (30763/200000)⟩, ⟨568, true, (9359/40000)⟩, ⟨468, true, (84983/500000)⟩, ⟨179, true, (96231/1000000)⟩, ⟨169, true, (102821/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 4, 94, 15, 69, 9], ⟨168, false, (391/1000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 55, 95, 25, 102, 40, 94], ⟨236, true, (12869/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 87, 36, 0, 13, 54, 80], ⟨678, true, (129087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 88, 37, 1, 24, 87, 9], ⟨679, true, (6411/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 51, 93, 2, 104, 21, 55], ⟨16, true, (146361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 28, 96, 97, 49, 17], ⟨126, true, (77297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 16, 0, 98, 99, 93, 38], ⟨368, true, (96927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 88, 56, 20, 27, 95], ⟨347, true, (98431/500000)⟩⟩]
def state44 : List Endpoint := [⟨347, true, (98431/500000)⟩, ⟨368, true, (96927/1000000)⟩, ⟨126, true, (77297/500000)⟩, ⟨16, true, (146361/1000000)⟩, ⟨679, true, (6411/62500)⟩, ⟨678, true, (129087/1000000)⟩, ⟨236, true, (12869/100000)⟩, ⟨168, false, (391/1000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 89, 57, 21, 101, 95, 40], ⟨378, true, (106527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 90, 58, 22, 52, 35], ⟨479, true, (110821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 94, 2, 27, 51, 105], ⟨17, true, (38749/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 95, 3, 96, 21, 18], ⟨167, true, (124569/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 34, 93, 94, 92, 49], ⟨579, true, (15929/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 9, 3, 35, 57, 7, 42], ⟨127, true, (213267/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [73, 2, 93, 33, 56, 114, 113], ⟨27, true, (6867/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 93, 17, 34, 40, 100, 8], ⟨367, true, (52733/500000)⟩⟩]
def state45 : List Endpoint := [⟨367, true, (52733/500000)⟩, ⟨27, true, (6867/50000)⟩, ⟨127, true, (213267/1000000)⟩, ⟨579, true, (15929/125000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨17, true, (38749/250000)⟩, ⟨479, true, (110821/1000000)⟩, ⟨378, true, (106527/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨367, true, (52733/500000)⟩, ⟨27, true, (6867/50000)⟩, ⟨127, true, (213267/1000000)⟩, ⟨579, true, (15929/125000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨17, true, (38749/250000)⟩, ⟨378, true, (106527/1000000)⟩, ⟨368, true, (96927/1000000)⟩, ⟨16, true, (146361/1000000)⟩, ⟨679, true, (6411/62500)⟩, ⟨678, true, (129087/1000000)⟩, ⟨236, true, (12869/100000)⟩, ⟨168, false, (391/1000)⟩, ⟨356, false, (9357/20000)⟩, ⟨36, true, (21399/200000)⟩, ⟨478, true, (30763/200000)⟩, ⟨568, true, (9359/40000)⟩, ⟨468, true, (84983/500000)⟩, ⟨179, true, (96231/1000000)⟩, ⟨247, true, (1001/3125)⟩, ⟨245, true, (384561/1000000)⟩, ⟨56, true, (5653/20000)⟩, ⟨157, true, (104789/1000000)⟩, ⟨234, true, (6103/40000)⟩, ⟨279, true, (156491/1000000)⟩, ⟨467, true, (1679/12500)⟩, ⟨67, true, (1933/20000)⟩, ⟨356, true, (39629/200000)⟩, ⟨149, true, (49657/500000)⟩, ⟨358, true, (102317/1000000)⟩, ⟨38, true, (99733/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 29, 30, 31, 35, 36, 37, 38, 40, 41, 42, 43, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 42, [0, 55], ⟨35, true, (176329/250000)⟩⟩, ⟨.polynomial 43, [56, 11], ⟨58, true, (728937/1000000)⟩⟩, ⟨.polynomial 44, [67, 6], ⟨124, true, (724419/1000000)⟩⟩, ⟨.polynomial 45, [68, 12], ⟨249, true, (351213/500000)⟩⟩, ⟨.polynomial 46, [5, 76, 70], ⟨25, true, (16167/50000)⟩⟩, ⟨.polynomial 47, [19, 13, 66], ⟨13, true, (86589/250000)⟩⟩, ⟨.polynomial 49, [79, 11, 63], ⟨14, true, (85249/250000)⟩⟩, ⟨.polynomial 50, [81, 77, 24], ⟨48, true, (177983/500000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (177983/500000)⟩, ⟨14, true, (85249/250000)⟩, ⟨13, true, (86589/250000)⟩, ⟨25, true, (16167/50000)⟩, ⟨249, true, (351213/500000)⟩, ⟨124, true, (724419/1000000)⟩, ⟨58, true, (728937/1000000)⟩, ⟨35, true, (176329/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 73, [34, 78, 18], ⟨78, true, (318737/1000000)⟩⟩, ⟨.polynomial 51, [20, 76, 36], ⟨235, true, (83967/200000)⟩⟩, ⟨.polynomial 53, [21, 75, 10], ⟨237, true, (81789/250000)⟩⟩, ⟨.polynomial 54, [77, 13, 33], ⟨125, true, (25691/62500)⟩⟩, ⟨.polynomial 55, [78, 36, 15], ⟨259, true, (376923/1000000)⟩⟩, ⟨.polynomial 56, [70, 38, 17], ⟨146, true, (351889/1000000)⟩⟩, ⟨.polynomial 57, [71, 29, 68], ⟨148, true, (67963/200000)⟩⟩, ⟨.polynomial 58, [37, 70, 19], ⟨156, true, (161179/500000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (161179/500000)⟩, ⟨148, true, (67963/200000)⟩, ⟨146, true, (351889/1000000)⟩, ⟨259, true, (376923/1000000)⟩, ⟨125, true, (25691/62500)⟩, ⟨237, true, (81789/250000)⟩, ⟨235, true, (83967/200000)⟩, ⟨78, true, (318737/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [71, 19, 25], ⟨569, true, (5047/15625)⟩⟩, ⟨.polynomial 60, [94, 15, 12, 47, 69], ⟨28, true, (22827/200000)⟩⟩, ⟨.polynomial 3, [17, 88, 48, 39, 64], ⟨36, true, (53499/500000)⟩⟩, ⟨.polynomial 4, [16, 86, 87, 7, 61], ⟨126, true, (30923/200000)⟩⟩, ⟨.polynomial 5, [88, 7, 16, 87, 62], ⟨269, true, (146973/1000000)⟩⟩, ⟨.polynomial 6, [98, 50, 20, 90, 65], ⟨38, true, (99749/1000000)⟩⟩, ⟨.polynomial 9, [84, 29, 51, 83, 35], ⟨138, true, (65093/500000)⟩⟩, ⟨.polynomial 62, [46, 8, 20, 86, 60], ⟨248, true, (136017/1000000)⟩⟩]
def state48 : List Endpoint := [⟨248, true, (136017/1000000)⟩, ⟨138, true, (65093/500000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨269, true, (146973/1000000)⟩, ⟨126, true, (30923/200000)⟩, ⟨36, true, (53499/500000)⟩, ⟨28, true, (22827/200000)⟩, ⟨569, true, (5047/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 10, [23, 79, 96, 51, 71], ⟨357, true, (161779/1000000)⟩⟩, ⟨.polynomial 63, [97, 41, 23, 80, 72], ⟨578, true, (21553/125000)⟩⟩, ⟨.polynomial 11, [102, 54, 97, 23, 76], ⟨129, true, (101737/1000000)⟩⟩, ⟨.polynomial 12, [21, 83, 98, 89, 75], ⟨139, true, (61759/500000)⟩⟩, ⟨.polynomial 14, [6, 87, 26, 91, 77], ⟨358, true, (102349/1000000)⟩⟩, ⟨.polynomial 15, [25, 85, 2, 87, 67], ⟨149, true, (2483/25000)⟩⟩, ⟨.polynomial 16, [92, 100, 14, 8, 91, 28, 75], ⟨356, true, (99109/500000)⟩⟩, ⟨.polynomial 17, [49, 54, 91, 28, 3, 50, 71], ⟨137, true, (27751/200000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (27751/200000)⟩, ⟨356, true, (99109/500000)⟩, ⟨149, true, (2483/25000)⟩, ⟨358, true, (102349/1000000)⟩, ⟨139, true, (61759/500000)⟩, ⟨129, true, (101737/1000000)⟩, ⟨578, true, (21553/125000)⟩, ⟨357, true, (161779/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 74, [42, 27, 23, 99, 102, 98, 71], ⟨67, true, (6051/62500)⟩⟩, ⟨.polynomial 21, [53, 94, 100, 97, 101, 95, 76], ⟨456, true, (39713/200000)⟩⟩, ⟨.polynomial 22, [102, 2, 99, 98, 53, 95, 77], ⟨467, true, (8397/62500)⟩⟩, ⟨.polynomial 65, [100, 5, 44, 32, 14, 92, 67], ⟨279, true, (156549/1000000)⟩⟩, ⟨.polynomial 66, [99, 16, 12, 97, 105, 22, 48], ⟨234, true, (19103/125000)⟩⟩, ⟨.polynomial 67, [57, 55, 95, 39, 24, 94, 77], ⟨157, true, (104843/1000000)⟩⟩, ⟨.polynomial 68, [115, 54, 28, 108, 33, 45, 90], ⟨268, true, (13141/125000)⟩⟩, ⟨.polynomial 30, [20, 47, 100], ⟨13, true, (346359/1000000)⟩⟩]
def state50 : List Endpoint := [⟨13, true, (346359/1000000)⟩, ⟨268, true, (13141/125000)⟩, ⟨157, true, (104843/1000000)⟩, ⟨234, true, (19103/125000)⟩, ⟨279, true, (156549/1000000)⟩, ⟨467, true, (8397/62500)⟩, ⟨456, true, (39713/200000)⟩, ⟨67, true, (6051/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨13, true, (346359/1000000)⟩, ⟨268, true, (13141/125000)⟩, ⟨157, true, (104843/1000000)⟩, ⟨234, true, (19103/125000)⟩, ⟨279, true, (156549/1000000)⟩, ⟨467, true, (8397/62500)⟩, ⟨456, true, (39713/200000)⟩, ⟨67, true, (6051/62500)⟩, ⟨356, true, (99109/500000)⟩, ⟨149, true, (2483/25000)⟩, ⟨358, true, (102349/1000000)⟩, ⟨139, true, (61759/500000)⟩, ⟨129, true, (101737/1000000)⟩, ⟨578, true, (21553/125000)⟩, ⟨357, true, (161779/1000000)⟩, ⟨138, true, (65093/500000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨126, true, (30923/200000)⟩, ⟨36, true, (53499/500000)⟩, ⟨28, true, (22827/200000)⟩, ⟨569, true, (5047/15625)⟩, ⟨148, true, (67963/200000)⟩, ⟨237, true, (81789/250000)⟩, ⟨48, true, (177983/500000)⟩, ⟨14, true, (85249/250000)⟩, ⟨25, true, (16167/50000)⟩, ⟨249, true, (351213/500000)⟩, ⟨124, true, (724419/1000000)⟩, ⟨58, true, (728937/1000000)⟩, ⟨35, true, (176329/250000)⟩, ⟨367, true, (52733/500000)⟩, ⟨27, true, (6867/50000)⟩, ⟨127, true, (213267/1000000)⟩, ⟨167, true, (124569/1000000)⟩, ⟨17, true, (38749/250000)⟩, ⟨378, true, (106527/1000000)⟩, ⟨16, true, (146361/1000000)⟩, ⟨678, true, (129087/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 48, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 31, [18, 7, 30], ⟨37, true, (1933/6250)⟩⟩, ⟨.polynomial 69, [80, 8, 63], ⟨56, true, (4419/15625)⟩⟩, ⟨.polynomial 34, [77, 76, 8], ⟨245, true, (76913/200000)⟩⟩, ⟨.polynomial 35, [78, 75, 8], ⟨247, true, (10011/31250)⟩⟩, ⟨.polynomial 71, [77, 36, 6], ⟨125, true, (41111/100000)⟩⟩, ⟨.polynomial 36, [77, 6, 42], ⟨278, true, (65443/200000)⟩⟩, ⟨.polynomial 37, [70, 11, 39], ⟨146, true, (351921/1000000)⟩⟩, ⟨.polynomial 72, [9, 20, 68], ⟨158, true, (370267/1000000)⟩⟩]
def state51 : List Endpoint := [⟨158, true, (370267/1000000)⟩, ⟨146, true, (351921/1000000)⟩, ⟨278, true, (65443/200000)⟩, ⟨125, true, (41111/100000)⟩, ⟨247, true, (10011/31250)⟩, ⟨245, true, (76913/200000)⟩, ⟨56, true, (4419/15625)⟩, ⟨37, true, (1933/6250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 81, 87, 39, 27, 61], ⟨78, false, (609907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 17, 7, 27, 87, 20, 72], ⟨169, true, (102847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 24, 89, 9, 88, 21, 73], ⟨179, true, (48119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 79, 47, 29, 34, 81, 32], ⟨468, true, (42517/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 80, 48, 30, 40, 22, 4], ⟨568, true, (234077/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 75, 20, 92, 36, 79, 1], ⟨478, true, (4809/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 76, 21, 93, 42, 1], ⟨578, true, (86221/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 2, 92, 13, 44, 31], ⟨36, true, (53511/500000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (53511/500000)⟩, ⟨578, true, (86221/500000)⟩, ⟨478, true, (4809/31250)⟩, ⟨568, true, (234077/1000000)⟩, ⟨468, true, (42517/250000)⟩, ⟨179, true, (48119/500000)⟩, ⟨169, true, (102847/1000000)⟩, ⟨78, false, (609907/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 3, 93, 14, 75, 26], ⟨356, false, (233827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 4, 94, 15, 69, 9], ⟨168, false, (390841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 55, 95, 25, 102, 40, 94], ⟨236, true, (2011/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [69, 87, 36, 0, 13, 54, 80], ⟨678, true, (32293/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 88, 37, 1, 24, 87, 9], ⟨679, true, (51293/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 51, 93, 2, 104, 21, 55], ⟨16, true, (146487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 28, 96, 97, 49, 17], ⟨126, true, (77311/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 16, 0, 98, 99, 93, 38], ⟨368, true, (19389/200000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (19389/200000)⟩, ⟨126, true, (77311/500000)⟩, ⟨16, true, (146487/1000000)⟩, ⟨679, true, (51293/500000)⟩, ⟨678, true, (32293/250000)⟩, ⟨236, true, (2011/15625)⟩, ⟨168, false, (390841/1000000)⟩, ⟨356, false, (233827/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 88, 56, 20, 27, 95], ⟨347, true, (196907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 89, 57, 21, 101, 95, 40], ⟨378, true, (106591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 90, 58, 22, 52, 35], ⟨479, true, (110831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 94, 2, 27, 51, 105], ⟨17, true, (77543/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 95, 3, 96, 21, 18], ⟨167, true, (24917/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 34, 93, 94, 92, 49], ⟨579, true, (63723/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 9, 3, 35, 57, 7, 42], ⟨127, true, (213297/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [73, 2, 93, 33, 56, 114, 113], ⟨27, true, (137361/1000000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (137361/1000000)⟩, ⟨127, true, (213297/1000000)⟩, ⟨579, true, (63723/500000)⟩, ⟨167, true, (24917/200000)⟩, ⟨17, true, (77543/500000)⟩, ⟨479, true, (110831/1000000)⟩, ⟨378, true, (106591/1000000)⟩, ⟨347, true, (196907/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨27, true, (137361/1000000)⟩, ⟨127, true, (213297/1000000)⟩, ⟨579, true, (63723/500000)⟩, ⟨167, true, (24917/200000)⟩, ⟨17, true, (77543/500000)⟩, ⟨378, true, (106591/1000000)⟩, ⟨368, true, (19389/200000)⟩, ⟨16, true, (146487/1000000)⟩, ⟨679, true, (51293/500000)⟩, ⟨678, true, (32293/250000)⟩, ⟨236, true, (2011/15625)⟩, ⟨168, false, (390841/1000000)⟩, ⟨356, false, (233827/500000)⟩, ⟨36, true, (53511/500000)⟩, ⟨578, true, (86221/500000)⟩, ⟨478, true, (4809/31250)⟩, ⟨568, true, (234077/1000000)⟩, ⟨468, true, (42517/250000)⟩, ⟨179, true, (48119/500000)⟩, ⟨247, true, (10011/31250)⟩, ⟨245, true, (76913/200000)⟩, ⟨56, true, (4419/15625)⟩, ⟨157, true, (104843/1000000)⟩, ⟨234, true, (19103/125000)⟩, ⟨279, true, (156549/1000000)⟩, ⟨467, true, (8397/62500)⟩, ⟨67, true, (6051/62500)⟩, ⟨356, true, (99109/500000)⟩, ⟨149, true, (2483/25000)⟩, ⟨358, true, (102349/1000000)⟩, ⟨38, true, (99749/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30, 34, 35, 36, 37, 39, 40, 41, 42, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 54, 14, 22, 27, 61, 6], ⟨367, true, (105477/1000000)⟩⟩, ⟨.polynomial 42, [0, 56], ⟨35, true, (705327/1000000)⟩⟩, ⟨.polynomial 43, [57, 11], ⟨58, true, (364511/500000)⟩⟩, ⟨.polynomial 44, [68, 6], ⟨124, true, (144887/200000)⟩⟩, ⟨.polynomial 45, [69, 12], ⟨249, true, (175609/250000)⟩⟩, ⟨.polynomial 46, [5, 77, 71], ⟨25, true, (323361/1000000)⟩⟩, ⟨.polynomial 47, [19, 13, 67], ⟨13, true, (346509/1000000)⟩⟩, ⟨.polynomial 49, [80, 11, 64], ⟨14, true, (170543/500000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (170543/500000)⟩, ⟨13, true, (346509/1000000)⟩, ⟨25, true, (323361/1000000)⟩, ⟨249, true, (175609/250000)⟩, ⟨124, true, (144887/200000)⟩, ⟨58, true, (364511/500000)⟩, ⟨35, true, (705327/1000000)⟩, ⟨367, true, (105477/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [82, 78, 25], ⟨48, true, (89017/250000)⟩⟩, ⟨.polynomial 73, [35, 79, 18], ⟨78, true, (79747/250000)⟩⟩, ⟨.polynomial 51, [20, 77, 37], ⟨235, true, (209961/500000)⟩⟩, ⟨.polynomial 53, [21, 76, 10], ⟨237, true, (327181/1000000)⟩⟩, ⟨.polynomial 54, [78, 13, 34], ⟨125, true, (20557/50000)⟩⟩, ⟨.polynomial 55, [79, 37, 15], ⟨259, true, (75399/200000)⟩⟩, ⟨.polynomial 56, [71, 39, 17], ⟨146, true, (351937/1000000)⟩⟩, ⟨.polynomial 57, [72, 30, 69], ⟨148, true, (21243/62500)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (21243/62500)⟩, ⟨146, true, (351937/1000000)⟩, ⟨259, true, (75399/200000)⟩, ⟨125, true, (20557/50000)⟩, ⟨237, true, (327181/1000000)⟩, ⟨235, true, (209961/500000)⟩, ⟨78, true, (79747/250000)⟩, ⟨48, true, (89017/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [38, 71, 19], ⟨156, true, (80607/250000)⟩⟩, ⟨.polynomial 59, [72, 19, 25], ⟨569, true, (40379/125000)⟩⟩, ⟨.polynomial 60, [95, 15, 12, 48, 70], ⟨28, true, (14269/125000)⟩⟩, ⟨.polynomial 3, [17, 89, 49, 40, 65], ⟨36, true, (6689/62500)⟩⟩, ⟨.polynomial 4, [16, 87, 88, 7, 62], ⟨126, true, (154629/1000000)⟩⟩, ⟨.polynomial 5, [89, 7, 16, 88, 63], ⟨269, true, (18373/125000)⟩⟩, ⟨.polynomial 6, [99, 51, 20, 91, 66], ⟨38, true, (49877/500000)⟩⟩, ⟨.polynomial 9, [85, 29, 52, 84, 35], ⟨138, true, (130267/1000000)⟩⟩]
def state57 : List Endpoint := [⟨138, true, (130267/1000000)⟩, ⟨38, true, (49877/500000)⟩, ⟨269, true, (18373/125000)⟩, ⟨126, true, (154629/1000000)⟩, ⟨36, true, (6689/62500)⟩, ⟨28, true, (14269/125000)⟩, ⟨569, true, (40379/125000)⟩, ⟨156, true, (80607/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [47, 8, 20, 87, 61], ⟨248, true, (2127/15625)⟩⟩, ⟨.polynomial 10, [23, 80, 97, 52, 72], ⟨357, true, (80897/500000)⟩⟩, ⟨.polynomial 63, [98, 42, 23, 81, 73], ⟨578, true, (86229/500000)⟩⟩, ⟨.polynomial 11, [103, 55, 98, 23, 77], ⟨129, true, (5087/50000)⟩⟩, ⟨.polynomial 12, [21, 84, 99, 90, 76], ⟨139, true, (6177/50000)⟩⟩, ⟨.polynomial 14, [6, 88, 26, 92, 78], ⟨358, true, (2559/25000)⟩⟩, ⟨.polynomial 15, [25, 86, 2, 88, 68], ⟨149, true, (49661/500000)⟩⟩, ⟨.polynomial 16, [93, 101, 14, 8, 92, 28, 76], ⟨356, true, (1239/6250)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (1239/6250)⟩, ⟨149, true, (49661/500000)⟩, ⟨358, true, (2559/25000)⟩, ⟨139, true, (6177/50000)⟩, ⟨129, true, (5087/50000)⟩, ⟨578, true, (86229/500000)⟩, ⟨357, true, (80897/500000)⟩, ⟨248, true, (2127/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [50, 55, 92, 28, 3, 51, 72], ⟨137, true, (69399/500000)⟩⟩, ⟨.polynomial 74, [42, 27, 23, 100, 103, 99, 72], ⟨67, true, (96881/1000000)⟩⟩, ⟨.polynomial 21, [54, 95, 101, 98, 102, 96, 77], ⟨456, true, (99283/500000)⟩⟩, ⟨.polynomial 22, [103, 2, 100, 99, 54, 96, 78], ⟨467, true, (67181/500000)⟩⟩, ⟨.polynomial 65, [101, 5, 44, 32, 14, 93, 68], ⟨279, true, (31313/200000)⟩⟩, ⟨.polynomial 66, [100, 16, 12, 98, 106, 22, 48], ⟨234, true, (4779/31250)⟩⟩, ⟨.polynomial 67, [58, 56, 96, 39, 24, 95, 78], ⟨157, true, (104857/1000000)⟩⟩, ⟨.polynomial 68, [116, 55, 28, 109, 33, 45, 91], ⟨268, true, (105157/1000000)⟩⟩]
def state59 : List Endpoint := [⟨268, true, (105157/1000000)⟩, ⟨157, true, (104857/1000000)⟩, ⟨234, true, (4779/31250)⟩, ⟨279, true, (31313/200000)⟩, ⟨467, true, (67181/500000)⟩, ⟨456, true, (99283/500000)⟩, ⟨67, true, (96881/1000000)⟩, ⟨137, true, (69399/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨268, true, (105157/1000000)⟩, ⟨157, true, (104857/1000000)⟩, ⟨234, true, (4779/31250)⟩, ⟨279, true, (31313/200000)⟩, ⟨467, true, (67181/500000)⟩, ⟨456, true, (99283/500000)⟩, ⟨67, true, (96881/1000000)⟩, ⟨356, true, (1239/6250)⟩, ⟨149, true, (49661/500000)⟩, ⟨358, true, (2559/25000)⟩, ⟨139, true, (6177/50000)⟩, ⟨129, true, (5087/50000)⟩, ⟨578, true, (86229/500000)⟩, ⟨357, true, (80897/500000)⟩, ⟨138, true, (130267/1000000)⟩, ⟨38, true, (49877/500000)⟩, ⟨126, true, (154629/1000000)⟩, ⟨36, true, (6689/62500)⟩, ⟨28, true, (14269/125000)⟩, ⟨569, true, (40379/125000)⟩, ⟨148, true, (21243/62500)⟩, ⟨237, true, (327181/1000000)⟩, ⟨48, true, (89017/250000)⟩, ⟨14, true, (170543/500000)⟩, ⟨25, true, (323361/1000000)⟩, ⟨249, true, (175609/250000)⟩, ⟨124, true, (144887/200000)⟩, ⟨58, true, (364511/500000)⟩, ⟨35, true, (705327/1000000)⟩, ⟨367, true, (105477/1000000)⟩, ⟨27, true, (137361/1000000)⟩, ⟨127, true, (213297/1000000)⟩, ⟨167, true, (24917/200000)⟩, ⟨17, true, (77543/500000)⟩, ⟨378, true, (106591/1000000)⟩, ⟨16, true, (146487/1000000)⟩, ⟨678, true, (32293/250000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 28, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 30, [17, 35, 66], ⟨13, true, (346511/1000000)⟩⟩, ⟨.polynomial 31, [18, 7, 30], ⟨37, true, (154691/500000)⟩⟩, ⟨.polynomial 69, [79, 8, 62], ⟨56, true, (282881/1000000)⟩⟩, ⟨.polynomial 34, [76, 75, 8], ⟨245, true, (192283/500000)⟩⟩, ⟨.polynomial 35, [77, 74, 8], ⟨247, true, (160181/500000)⟩⟩, ⟨.polynomial 71, [76, 36, 6], ⟨125, true, (205577/500000)⟩⟩, ⟨.polynomial 36, [76, 6, 42], ⟨278, true, (327329/1000000)⟩⟩, ⟨.polynomial 37, [69, 11, 39], ⟨146, true, (351947/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (351947/1000000)⟩, ⟨278, true, (327329/1000000)⟩, ⟨125, true, (205577/500000)⟩, ⟨247, true, (160181/500000)⟩, ⟨245, true, (192283/500000)⟩, ⟨56, true, (282881/1000000)⟩, ⟨37, true, (154691/500000)⟩, ⟨13, true, (346511/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [9, 20, 67], ⟨158, true, (74063/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 80, 86, 39, 27, 60], ⟨78, false, (38119/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 17, 7, 27, 86, 20, 71], ⟨169, true, (12857/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 24, 88, 9, 87, 21, 72], ⟨179, true, (1203/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [68, 78, 47, 29, 34, 80, 32], ⟨468, true, (21263/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 79, 48, 30, 40, 22, 4], ⟨568, true, (46823/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 74, 20, 91, 36, 78, 1], ⟨478, true, (153913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 75, 21, 92, 42, 1], ⟨578, true, (10779/62500)⟩⟩]
def state61 : List Endpoint := [⟨578, true, (10779/62500)⟩, ⟨478, true, (153913/1000000)⟩, ⟨568, true, (46823/200000)⟩, ⟨468, true, (21263/125000)⟩, ⟨179, true, (1203/12500)⟩, ⟨169, true, (12857/125000)⟩, ⟨78, false, (38119/62500)⟩, ⟨158, true, (74063/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [67, 2, 91, 13, 44, 31], ⟨36, true, (107033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [68, 3, 92, 14, 74, 26], ⟨356, false, (233789/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [69, 4, 93, 15, 68, 9], ⟨168, false, (19539/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 55, 94, 25, 101, 40, 93], ⟨236, true, (32177/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 86, 36, 0, 13, 54, 79], ⟨678, true, (129203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 87, 37, 1, 24, 86, 9], ⟨679, true, (25647/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [61, 51, 92, 2, 103, 21, 55], ⟨16, true, (146531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [70, 28, 95, 96, 49, 17], ⟨126, true, (154631/1000000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (154631/1000000)⟩, ⟨16, true, (146531/1000000)⟩, ⟨679, true, (25647/250000)⟩, ⟨678, true, (129203/1000000)⟩, ⟨236, true, (32177/250000)⟩, ⟨168, false, (19539/50000)⟩, ⟨356, false, (233789/500000)⟩, ⟨36, true, (107033/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 16, 0, 97, 98, 92, 38], ⟨368, true, (48477/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 87, 56, 20, 27, 94], ⟨347, true, (196923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 88, 57, 21, 100, 94, 40], ⟨378, true, (106621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [73, 89, 58, 22, 52, 35], ⟨479, true, (55417/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [70, 0, 93, 2, 27, 51, 104], ⟨17, true, (77559/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 1, 94, 3, 95, 21, 18], ⟨167, true, (12459/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [68, 0, 34, 92, 93, 91, 49], ⟨579, true, (2549/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [68, 9, 3, 35, 57, 7, 42], ⟨127, true, (42661/200000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (42661/200000)⟩, ⟨579, true, (2549/20000)⟩, ⟨167, true, (12459/100000)⟩, ⟨17, true, (77559/500000)⟩, ⟨479, true, (55417/500000)⟩, ⟨378, true, (106621/1000000)⟩, ⟨347, true, (196923/1000000)⟩, ⟨368, true, (48477/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨127, true, (42661/200000)⟩, ⟨579, true, (2549/20000)⟩, ⟨167, true, (12459/100000)⟩, ⟨17, true, (77559/500000)⟩, ⟨479, true, (55417/500000)⟩, ⟨378, true, (106621/1000000)⟩, ⟨368, true, (48477/500000)⟩, ⟨16, true, (146531/1000000)⟩, ⟨679, true, (25647/250000)⟩, ⟨678, true, (129203/1000000)⟩, ⟨236, true, (32177/250000)⟩, ⟨168, false, (19539/50000)⟩, ⟨356, false, (233789/500000)⟩, ⟨36, true, (107033/1000000)⟩, ⟨578, true, (10779/62500)⟩, ⟨478, true, (153913/1000000)⟩, ⟨568, true, (46823/200000)⟩, ⟨468, true, (21263/125000)⟩, ⟨179, true, (1203/12500)⟩, ⟨78, false, (38119/62500)⟩, ⟨247, true, (160181/500000)⟩, ⟨245, true, (192283/500000)⟩, ⟨157, true, (104857/1000000)⟩, ⟨234, true, (4779/31250)⟩, ⟨279, true, (31313/200000)⟩, ⟨467, true, (67181/500000)⟩, ⟨456, true, (99283/500000)⟩, ⟨67, true, (96881/1000000)⟩, ⟨356, true, (1239/6250)⟩, ⟨149, true, (49661/500000)⟩, ⟨358, true, (2559/25000)⟩, ⟨25, true, (323361/1000000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 27, 28, 33, 34, 35, 36, 37, 38, 39, 40, 41, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [36, 2, 55, 22, 31, 76, 75], ⟨27, true, (137367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [36, 55, 15, 23, 29, 62, 7], ⟨367, true, (105481/1000000)⟩⟩, ⟨.polynomial 42, [0, 57], ⟨35, true, (705331/1000000)⟩⟩, ⟨.polynomial 43, [58, 12], ⟨58, true, (729053/1000000)⟩⟩, ⟨.polynomial 44, [69, 6], ⟨124, true, (18111/25000)⟩⟩, ⟨.polynomial 45, [70, 13], ⟨249, true, (351219/500000)⟩⟩, ⟨.polynomial 46, [5, 78, 72], ⟨25, true, (323367/1000000)⟩⟩, ⟨.polynomial 47, [20, 14, 68], ⟨13, true, (86641/250000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (86641/250000)⟩, ⟨25, true, (323367/1000000)⟩, ⟨249, true, (351219/500000)⟩, ⟨124, true, (18111/25000)⟩, ⟨58, true, (729053/1000000)⟩, ⟨35, true, (705331/1000000)⟩, ⟨367, true, (105481/1000000)⟩, ⟨27, true, (137367/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 49, [81, 11, 65], ⟨14, true, (170559/500000)⟩⟩, ⟨.polynomial 50, [83, 79, 26], ⟨48, true, (44513/125000)⟩⟩, ⟨.polynomial 73, [37, 80, 19], ⟨78, true, (79771/250000)⟩⟩, ⟨.polynomial 51, [21, 78, 39], ⟨235, true, (104987/250000)⟩⟩, ⟨.polynomial 53, [22, 77, 10], ⟨237, true, (327189/1000000)⟩⟩, ⟨.polynomial 54, [79, 13, 35], ⟨125, true, (205581/500000)⟩⟩, ⟨.polynomial 55, [80, 38, 15], ⟨259, true, (75403/200000)⟩⟩, ⟨.polynomial 56, [72, 40, 17], ⟨146, true, (21997/62500)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (21997/62500)⟩, ⟨259, true, (75403/200000)⟩, ⟨125, true, (205581/500000)⟩, ⟨237, true, (327189/1000000)⟩, ⟨235, true, (104987/250000)⟩, ⟨78, true, (79771/250000)⟩, ⟨48, true, (44513/125000)⟩, ⟨14, true, (170559/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [73, 31, 70], ⟨148, true, (339913/1000000)⟩⟩, ⟨.polynomial 58, [39, 72, 19], ⟨156, true, (322447/1000000)⟩⟩, ⟨.polynomial 59, [73, 19, 26], ⟨569, true, (161519/500000)⟩⟩, ⟨.polynomial 4, [14, 86, 87, 5, 61], ⟨126, true, (19329/125000)⟩⟩, ⟨.polynomial 5, [88, 5, 14, 87, 62], ⟨269, true, (146987/1000000)⟩⟩, ⟨.polynomial 6, [98, 51, 18, 90, 65], ⟨38, true, (24939/250000)⟩⟩, ⟨.polynomial 9, [84, 28, 52, 83, 34], ⟨138, true, (130301/1000000)⟩⟩, ⟨.polynomial 62, [46, 6, 18, 86, 61], ⟨248, true, (136173/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (136173/1000000)⟩, ⟨138, true, (130301/1000000)⟩, ⟨38, true, (24939/250000)⟩, ⟨269, true, (146987/1000000)⟩, ⟨126, true, (19329/125000)⟩, ⟨569, true, (161519/500000)⟩, ⟨156, true, (322447/1000000)⟩, ⟨148, true, (339913/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 10, [21, 79, 96, 52, 71], ⟨357, true, (80899/500000)⟩⟩, ⟨.polynomial 63, [97, 41, 21, 80, 72], ⟨578, true, (17247/100000)⟩⟩, ⟨.polynomial 11, [102, 55, 97, 21, 76], ⟨129, true, (101741/1000000)⟩⟩, ⟨.polynomial 12, [19, 83, 98, 89, 75], ⟨139, true, (30887/250000)⟩⟩, ⟨.polynomial 14, [6, 87, 24, 91, 77], ⟨358, true, (25591/250000)⟩⟩, ⟨.polynomial 16, [91, 99, 11, 7, 90, 25, 74], ⟨356, true, (198247/1000000)⟩⟩, ⟨.polynomial 17, [48, 53, 90, 25, 2, 50, 70], ⟨137, true, (27763/200000)⟩⟩, ⟨.polynomial 74, [40, 24, 20, 98, 101, 97, 70], ⟨67, true, (19381/200000)⟩⟩]
def state67 : List Endpoint := [⟨67, true, (19381/200000)⟩, ⟨137, true, (27763/200000)⟩, ⟨356, true, (198247/1000000)⟩, ⟨358, true, (25591/250000)⟩, ⟨139, true, (30887/250000)⟩, ⟨129, true, (101741/1000000)⟩, ⟨578, true, (17247/100000)⟩, ⟨357, true, (80899/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 22, [100, 1, 97, 96, 52, 93, 75], ⟨467, true, (67183/500000)⟩⟩, ⟨.polynomial 65, [98, 62, 41, 28, 12, 90, 66], ⟨279, true, (19571/125000)⟩⟩, ⟨.polynomial 66, [97, 14, 10, 95, 103, 18, 45], ⟨234, true, (76483/500000)⟩⟩, ⟨.polynomial 67, [56, 53, 93, 35, 20, 92, 75], ⟨157, true, (104861/1000000)⟩⟩, ⟨.polynomial 68, [113, 52, 24, 106, 29, 42, 88], ⟨268, true, (6573/62500)⟩⟩, ⟨.polynomial 31, [50, 5, 35], ⟨37, true, (309419/1000000)⟩⟩, ⟨.polynomial 69, [110, 6, 93], ⟨56, true, (56581/200000)⟩⟩, ⟨.polynomial 35, [107, 104, 6], ⟨247, true, (160183/500000)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (160183/500000)⟩, ⟨56, true, (56581/200000)⟩, ⟨37, true, (309419/1000000)⟩, ⟨268, true, (6573/62500)⟩, ⟨157, true, (104861/1000000)⟩, ⟨234, true, (76483/500000)⟩, ⟨279, true, (19571/125000)⟩, ⟨467, true, (67183/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨247, true, (160183/500000)⟩, ⟨56, true, (56581/200000)⟩, ⟨37, true, (309419/1000000)⟩, ⟨268, true, (6573/62500)⟩, ⟨157, true, (104861/1000000)⟩, ⟨234, true, (76483/500000)⟩, ⟨279, true, (19571/125000)⟩, ⟨467, true, (67183/500000)⟩, ⟨67, true, (19381/200000)⟩, ⟨356, true, (198247/1000000)⟩, ⟨358, true, (25591/250000)⟩, ⟨139, true, (30887/250000)⟩, ⟨129, true, (101741/1000000)⟩, ⟨578, true, (17247/100000)⟩, ⟨357, true, (80899/500000)⟩, ⟨138, true, (130301/1000000)⟩, ⟨38, true, (24939/250000)⟩, ⟨126, true, (19329/125000)⟩, ⟨569, true, (161519/500000)⟩, ⟨148, true, (339913/1000000)⟩, ⟨237, true, (327189/1000000)⟩, ⟨48, true, (44513/125000)⟩, ⟨14, true, (170559/500000)⟩, ⟨13, true, (86641/250000)⟩, ⟨25, true, (323367/1000000)⟩, ⟨124, true, (18111/25000)⟩, ⟨58, true, (729053/1000000)⟩, ⟨35, true, (705331/1000000)⟩, ⟨367, true, (105481/1000000)⟩, ⟨127, true, (42661/200000)⟩, ⟨167, true, (12459/100000)⟩, ⟨17, true, (77559/500000)⟩, ⟨479, true, (55417/500000)⟩, ⟨378, true, (106621/1000000)⟩, ⟨16, true, (146531/1000000)⟩, ⟨678, true, (129203/1000000)⟩, ⟨36, true, (107033/1000000)⟩, ⟨78, false, (38119/62500)⟩, ⟨245, true, (192283/500000)⟩, ⟨456, true, (99283/500000)⟩, ⟨149, true, (49661/500000)⟩, ⟨469, false, (62513/100000)⟩, ⟨146, false, (38811/62500)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 27, 30, 31, 32, 33, 35, 36, 37, 38, 40, 42, 43, 44, 45, 47, 49, 53, 59, 61, 66, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 71, [73, 29, 4], ⟨125, true, (205583/500000)⟩⟩, ⟨.polynomial 36, [73, 4, 36], ⟨278, true, (327371/1000000)⟩⟩, ⟨.polynomial 37, [66, 9, 32], ⟨146, true, (87989/250000)⟩⟩, ⟨.polynomial 72, [7, 16, 64], ⟨158, true, (370331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 13, 5, 40, 82, 15, 67], ⟨169, true, (102859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 19, 84, 7, 83, 16, 68], ⟨179, true, (96241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 74, 40, 42, 27, 76, 25], ⟨468, true, (170117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [65, 75, 41, 43, 33, 17, 3], ⟨568, true, (14633/62500)⟩⟩]
def state69 : List Endpoint := [⟨568, true, (14633/62500)⟩, ⟨468, true, (170117/1000000)⟩, ⟨179, true, (96241/1000000)⟩, ⟨169, true, (102859/1000000)⟩, ⟨158, true, (370331/1000000)⟩, ⟨146, true, (87989/250000)⟩, ⟨278, true, (327371/1000000)⟩, ⟨125, true, (205583/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [63, 70, 16, 87, 29, 74, 1], ⟨478, true, (153921/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 71, 17, 88, 35, 1], ⟨578, true, (21559/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 2, 87, 11, 37, 26], ⟨36, true, (26759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [65, 3, 88, 12, 64, 7], ⟨168, false, (195379/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [49, 47, 89, 20, 95, 32, 88], ⟨236, true, (128709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 81, 30, 0, 11, 46, 74], ⟨678, true, (2019/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 82, 31, 1, 20, 81, 8], ⟨679, true, (102589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [58, 43, 87, 2, 97, 38, 46], ⟨16, true, (73273/500000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (73273/500000)⟩, ⟨679, true, (102589/1000000)⟩, ⟨678, true, (2019/15625)⟩, ⟨236, true, (128709/1000000)⟩, ⟨168, false, (195379/500000)⟩, ⟨36, true, (26759/250000)⟩, ⟨578, true, (21559/125000)⟩, ⟨478, true, (153921/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [67, 55, 90, 91, 41, 15], ⟨126, true, (154633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 14, 0, 92, 93, 87, 32], ⟨368, true, (96957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 82, 47, 18, 23, 89], ⟨347, true, (196929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 83, 48, 19, 95, 89, 34], ⟨378, true, (106633/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 52, 87, 1, 43, 42, 98], ⟨17, true, (19391/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 53, 88, 2, 89, 18, 16], ⟨167, true, (7787/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [64, 0, 29, 86, 87, 85, 40], ⟨579, true, (127451/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [64, 8, 55, 30, 48, 6, 35], ⟨127, true, (53327/250000)⟩⟩]
def state71 : List Endpoint := [⟨127, true, (53327/250000)⟩, ⟨579, true, (127451/1000000)⟩, ⟨167, true, (7787/62500)⟩, ⟨17, true, (19391/125000)⟩, ⟨378, true, (106633/1000000)⟩, ⟨347, true, (196929/1000000)⟩, ⟨368, true, (96957/1000000)⟩, ⟨126, true, (154633/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨127, true, (53327/250000)⟩, ⟨579, true, (127451/1000000)⟩, ⟨167, true, (7787/62500)⟩, ⟨17, true, (19391/125000)⟩, ⟨378, true, (106633/1000000)⟩, ⟨368, true, (96957/1000000)⟩, ⟨16, true, (73273/500000)⟩, ⟨679, true, (102589/1000000)⟩, ⟨678, true, (2019/15625)⟩, ⟨236, true, (128709/1000000)⟩, ⟨168, false, (195379/500000)⟩, ⟨36, true, (26759/250000)⟩, ⟨578, true, (21559/125000)⟩, ⟨478, true, (153921/1000000)⟩, ⟨568, true, (14633/62500)⟩, ⟨468, true, (170117/1000000)⟩, ⟨179, true, (96241/1000000)⟩, ⟨247, true, (160183/500000)⟩, ⟨56, true, (56581/200000)⟩, ⟨157, true, (104861/1000000)⟩, ⟨234, true, (76483/500000)⟩, ⟨279, true, (19571/125000)⟩, ⟨467, true, (67183/500000)⟩, ⟨67, true, (19381/200000)⟩, ⟨356, true, (198247/1000000)⟩, ⟨38, true, (24939/250000)⟩, ⟨25, true, (323367/1000000)⟩, ⟨245, true, (192283/500000)⟩, ⟨149, true, (49661/500000)⟩, ⟨237, false, (589701/1000000)⟩, ⟨158, false, (51495414077/63001000000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26038860387/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (21428457670369/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26071973762357/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (26616789/50200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 25, 28, 29, 30, 31, 32, 33, 40, 48, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [31, 2, 48, 19, 26, 68, 67], ⟨27, true, (137369/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 48, 13, 20, 25, 55, 6], ⟨367, true, (52741/500000)⟩⟩, ⟨.polynomial 42, [0, 50], ⟨35, true, (176333/250000)⟩⟩, ⟨.polynomial 43, [51, 11], ⟨58, true, (364533/500000)⟩⟩, ⟨.polynomial 44, [62, 6], ⟨124, true, (362221/500000)⟩⟩, ⟨.polynomial 45, [63, 12], ⟨249, true, (702439/1000000)⟩⟩, ⟨.polynomial 46, [5, 71, 65], ⟨25, true, (323369/1000000)⟩⟩, ⟨.polynomial 47, [18, 13, 61], ⟨13, true, (173291/500000)⟩⟩]
def state72 : List Endpoint := [⟨13, true, (173291/500000)⟩, ⟨25, true, (323369/1000000)⟩, ⟨249, true, (702439/1000000)⟩, ⟨124, true, (362221/500000)⟩, ⟨58, true, (364533/500000)⟩, ⟨35, true, (176333/250000)⟩, ⟨367, true, (52741/500000)⟩, ⟨27, true, (137369/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 50, [74, 71, 23], ⟨48, true, (356117/1000000)⟩⟩, ⟨.polynomial 73, [32, 72, 17], ⟨78, true, (319121/1000000)⟩⟩, ⟨.polynomial 51, [19, 70, 34], ⟨235, true, (104989/250000)⟩⟩, ⟨.polynomial 53, [20, 69, 9], ⟨237, true, (327191/1000000)⟩⟩, ⟨.polynomial 54, [71, 12, 31], ⟨125, true, (411169/1000000)⟩⟩, ⟨.polynomial 55, [72, 34, 14], ⟨259, true, (377019/1000000)⟩⟩, ⟨.polynomial 56, [64, 36, 16], ⟨146, true, (175979/500000)⟩⟩, ⟨.polynomial 57, [65, 28, 62], ⟨148, true, (339921/1000000)⟩⟩]
def state73 : List Endpoint := [⟨148, true, (339921/1000000)⟩, ⟨146, true, (175979/500000)⟩, ⟨259, true, (377019/1000000)⟩, ⟨125, true, (411169/1000000)⟩, ⟨237, true, (327191/1000000)⟩, ⟨235, true, (104989/250000)⟩, ⟨78, true, (319121/1000000)⟩, ⟨48, true, (356117/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 58, [35, 64, 18], ⟨156, true, (322453/1000000)⟩⟩, ⟨.polynomial 59, [65, 18, 24], ⟨569, true, (2019/6250)⟩⟩, ⟨.polynomial 60, [87, 14, 11, 43, 63], ⟨28, true, (1427/12500)⟩⟩, ⟨.polynomial 3, [16, 82, 44, 37, 59], ⟨36, true, (107037/1000000)⟩⟩, ⟨.polynomial 4, [15, 80, 81, 7, 57], ⟨126, true, (77317/500000)⟩⟩, ⟨.polynomial 62, [41, 5, 16, 77, 54], ⟨248, true, (136189/1000000)⟩⟩, ⟨.polynomial 75, [39, 50, 16, 72, 58], ⟨479, true, (22167/200000)⟩⟩, ⟨.polynomial 63, [88, 37, 19, 71, 64], ⟨578, true, (6899/40000)⟩⟩]
def state74 : List Endpoint := [⟨578, true, (6899/40000)⟩, ⟨479, true, (22167/200000)⟩, ⟨248, true, (136189/1000000)⟩, ⟨126, true, (77317/500000)⟩, ⟨36, true, (107037/1000000)⟩, ⟨28, true, (1427/12500)⟩, ⟨569, true, (2019/6250)⟩, ⟨156, true, (322453/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 12, [16, 73, 88, 79, 66], ⟨139, true, (2471/20000)⟩⟩, ⟨.polynomial 14, [50, 77, 21, 81, 68], ⟨358, true, (51183/500000)⟩⟩, ⟨.polynomial 16, [81, 89, 9, 51, 80, 22, 65], ⟨356, true, (198249/1000000)⟩⟩, ⟨.polynomial 17, [43, 47, 80, 22, 2, 44, 62], ⟨137, true, (138821/1000000)⟩⟩, ⟨.polynomial 74, [36, 21, 18, 88, 91, 87, 62], ⟨67, true, (19383/200000)⟩⟩, ⟨.polynomial 22, [90, 1, 87, 86, 46, 83, 67], ⟨467, true, (4199/31250)⟩⟩, ⟨.polynomial 66, [86, 9, 8, 84, 92, 15, 40], ⟨234, true, (152981/1000000)⟩⟩, ⟨.polynomial 67, [58, 47, 82, 31, 17, 81, 66], ⟨157, true, (52431/500000)⟩⟩]
def state75 : List Endpoint := [⟨157, true, (52431/500000)⟩, ⟨234, true, (152981/1000000)⟩, ⟨467, true, (4199/31250)⟩, ⟨67, true, (19383/200000)⟩, ⟨137, true, (138821/1000000)⟩, ⟨356, true, (198249/1000000)⟩, ⟨358, true, (51183/500000)⟩, ⟨139, true, (2471/20000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨157, true, (52431/500000)⟩, ⟨234, true, (152981/1000000)⟩, ⟨467, true, (4199/31250)⟩, ⟨67, true, (19383/200000)⟩, ⟨356, true, (198249/1000000)⟩, ⟨358, true, (51183/500000)⟩, ⟨139, true, (2471/20000)⟩, ⟨578, true, (6899/40000)⟩, ⟨479, true, (22167/200000)⟩, ⟨126, true, (77317/500000)⟩, ⟨36, true, (107037/1000000)⟩, ⟨28, true, (1427/12500)⟩, ⟨569, true, (2019/6250)⟩, ⟨148, true, (339921/1000000)⟩, ⟨237, true, (327191/1000000)⟩, ⟨235, true, (104989/250000)⟩, ⟨48, true, (356117/1000000)⟩, ⟨25, true, (323369/1000000)⟩, ⟨58, true, (364533/500000)⟩, ⟨35, true, (176333/250000)⟩, ⟨367, true, (52741/500000)⟩, ⟨27, true, (137369/1000000)⟩, ⟨127, true, (53327/250000)⟩, ⟨167, true, (7787/62500)⟩, ⟨17, true, (19391/125000)⟩, ⟨378, true, (106633/1000000)⟩, ⟨368, true, (96957/1000000)⟩, ⟨16, true, (73273/500000)⟩, ⟨679, true, (102589/1000000)⟩, ⟨678, true, (2019/15625)⟩, ⟨568, true, (14633/62500)⟩, ⟨38, true, (24939/250000)⟩, ⟨237, false, (589701/1000000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4087235093083/6275000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (124089033/251000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 20, 21, 23, 25, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 46, 57, 61, 64, 68, 70, 72, 76, 77, 78, 79, 80, 81, 82, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 68, [58, 30, 15, 53, 17, 26, 38], ⟨268, true, (26293/250000)⟩⟩, ⟨.polynomial 30, [11, 28, 46], ⟨13, true, (346583/1000000)⟩⟩, ⟨.polynomial 69, [57, 5, 43], ⟨56, true, (56583/200000)⟩⟩, ⟨.polynomial 35, [54, 51, 5], ⟨247, true, (20023/62500)⟩⟩, ⟨.polynomial 36, [52, 3, 33], ⟨278, true, (81847/250000)⟩⟩, ⟨.polynomial 37, [48, 7, 28], ⟨146, true, (8799/25000)⟩⟩, ⟨.polynomial 72, [6, 13, 46], ⟨158, true, (370337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [46, 56, 62, 28, 18, 43], ⟨78, false, (609903/1000000)⟩⟩]
def state76 : List Endpoint := [⟨78, false, (609903/1000000)⟩, ⟨158, true, (370337/1000000)⟩, ⟨146, true, (8799/25000)⟩, ⟨278, true, (81847/250000)⟩, ⟨247, true, (20023/62500)⟩, ⟨56, true, (56583/200000)⟩, ⟨13, true, (346583/1000000)⟩, ⟨268, true, (26293/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 12, 5, 18, 62, 14, 50], ⟨169, true, (5143/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 54, 36, 19, 25, 55, 22], ⟨468, true, (170121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [47, 55, 37, 20, 28, 15, 3], ⟨568, true, (117067/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [47, 0, 64, 8, 30, 42], ⟨36, true, (53519/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 41, 65, 15, 70, 26, 64], ⟨236, true, (12871/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [48, 58, 22, 0, 8, 38, 53], ⟨678, true, (64611/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [46, 34, 62, 1, 71, 12, 38], ⟨16, true, (18319/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [49, 58, 37, 11, 16, 62], ⟨347, true, (49233/250000)⟩⟩]
def state77 : List Endpoint := [⟨347, true, (49233/250000)⟩, ⟨16, true, (18319/125000)⟩, ⟨678, true, (64611/500000)⟩, ⟨236, true, (12871/100000)⟩, ⟨36, true, (53519/500000)⟩, ⟨568, true, (117067/500000)⟩, ⟨468, true, (170121/1000000)⟩, ⟨169, true, (5143/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨347, true, (49233/250000)⟩, ⟨16, true, (18319/125000)⟩, ⟨678, true, (64611/500000)⟩, ⟨236, true, (12871/100000)⟩, ⟨36, true, (53519/500000)⟩, ⟨468, true, (170121/1000000)⟩, ⟨169, true, (5143/50000)⟩, ⟨146, true, (8799/25000)⟩, ⟨479, true, (22167/200000)⟩, ⟨126, true, (77317/500000)⟩, ⟨569, true, (2019/6250)⟩, ⟨679, true, (102589/1000000)⟩, ⟨349, false, (2075879037/2520040000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 7, 10, 24, 25, 28, 44, 49, 57, 58, 60, 61, 64, 66, 69, 72] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [12, 8, 15, 0, 16, 7, 6], ⟨167, true, (124593/1000000)⟩⟩, ⟨.polynomial 43, [14, 3], ⟨58, true, (45567/62500)⟩⟩, ⟨.polynomial 44, [19, 1], ⟨124, true, (724443/1000000)⟩⟩, ⟨.polynomial 47, [7, 4, 19], ⟨13, true, (34659/100000)⟩⟩, ⟨.polynomial 50, [24, 23, 9], ⟨48, true, (356121/1000000)⟩⟩, ⟨.polynomial 52, [8, 14, 21], ⟨123, true, (47043/125000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (47043/125000)⟩, ⟨48, true, (356121/1000000)⟩, ⟨13, true, (34659/100000)⟩, ⟨124, true, (724443/1000000)⟩, ⟨58, true, (45567/62500)⟩, ⟨167, true, (124593/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-34659/100000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-356121/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-45567/62500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-47043/125000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-724443/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-2019/6250),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-102589/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (34659/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((34659/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (356121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((356121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (45567/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((45567/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (47043/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((47043/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (724443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((724443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (2019/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((2019/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (102589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((102589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(481067/1000000)), ((31/251),(55289/125000)), ((6911/12500),(220/251)), ((119817/250000),(220/251)), ((528101/1000000),(220/251)), ((75481/125000),(220/251)), ((152051/500000),(110777/200000)), ((43301/200000),(29143/62500)), ((296393/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((200253/250000),1), ((31/251),(402661/1000000)), ((31/251),(116047/250000)), ((765773/1000000),1)]

def box0 : Box := [((31/251),(481067/1000000)), ((31/251),(11063/25000)), ((6911/12500),(220/251)), ((119817/250000),(220/251)), ((528101/1000000),(220/251)), ((301873/500000),(220/251)), ((303939/1000000),(110777/200000)), ((43301/200000),(466451/1000000)), ((59079/200000),(83581/125000)), ((115879/250000),(156699/200000)), ((200253/250000),1), ((31/251),(403061/1000000)), ((31/251),(14521/31250)), ((382843/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(481067/1000000)⟩, ⟨1,3,true,(119817/250000)⟩, ⟨2,10,true,(200253/250000)⟩, ⟨2,11,false,(403061/1000000)⟩, ⟨3,2,true,(6911/12500)⟩, ⟨4,5,true,(301873/500000)⟩, ⟨5,13,true,(382843/500000)⟩, ⟨6,4,true,(528101/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(481067/1000000)), ((31/251),(55289/125000)), ((6911/12500),(220/251)), ((119817/250000),(220/251)), ((528101/1000000),(220/251)), ((75481/125000),(220/251)), ((152051/500000),(110777/200000)), ((43301/200000),(29143/62500)), ((296353/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((200253/250000),1), ((31/251),(402661/1000000)), ((31/251),(116047/250000)), ((765773/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(116047/250000)⟩, ⟨7,8,true,(296353/1000000)⟩, ⟨8,1,false,(55289/125000)⟩, ⟨8,6,true,(152051/500000)⟩, ⟨2,11,false,(402661/1000000)⟩, ⟨4,5,true,(75481/125000)⟩, ⟨5,13,true,(765773/1000000)⟩, ⟨9,7,false,(29143/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨7,8,true,(296393/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state78, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact coordinate_bounds p hbox hs hstate78


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmpm
